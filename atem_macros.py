#!/usr/bin/env python3
"""Convert an ATEM macro XML file to the switcher's binary format and upload it.

Usage:
    atem_macros.py encode   ServiceMacros.xml             # offline: show the binary
    atem_macros.py download --host 192.168.178.22         # read macros from the switcher
    atem_macros.py verify   ServiceMacros.xml --host ...  # compare XML against the switcher
    atem_macros.py upload   ServiceMacros.xml --host ...  # write macros to the switcher

Only the macro operations used by this project are supported; an unknown
operation aborts before anything is sent. Standard library only.
"""

import argparse
import random
import socket
import struct
import sys
import time
import xml.etree.ElementTree as ET

ATEM_PORT = 9910
MACRO_STORE = 0xFFFF
MAX_NAME = 20   # the switcher keeps only the first 20 characters of a macro name

# --------------------------------------------------------------------------
# XML -> binary macro operations
#
# Each operation is: uint16 length, uint16 opcode, then fields. Everything
# inside a macro is little-endian (unlike the network protocol around it).
# --------------------------------------------------------------------------

VIDEO_SOURCES = {
    "Black": 0,
    "Camera1": 1, "Camera2": 2, "Camera3": 3, "Camera4": 4,
    "Camera5": 5, "Camera6": 6, "Camera7": 7, "Camera8": 8,
    "ColorBars": 1000,
    "Color1": 2001, "Color2": 2002,
    "MediaPlayer1": 3010, "MediaPlayer1Key": 3011,
}

AUDIO_SOURCES = {
    "Camera1": 1, "Camera2": 2, "Camera3": 3, "Camera4": 4,
    "Camera5": 5, "Camera6": 6, "Camera7": 7, "Camera8": 8,
    "ExternalMic": 1301, "ExternalMic2": 1302,
}

TRANSITION_LAYERS = {"Background": 1, "Key1": 2, "Key2": 4, "Key3": 8, "Key4": 16}


def _bool(text):
    return {"True": 1, "False": 0}[text]


def _fixed(text):
    """16.16 fixed point, as used by DVE position/size/border fields."""
    return int(round(float(text) * 65536))


def _layers(text):
    value = 0
    for name in text.split(","):
        value |= TRANSITION_LAYERS[name.strip()]
    return value


def _me(a):
    return int(a["mixEffectBlockIndex"])


def _key(a):
    return int(a["keyIndex"])


def _op(opcode, body):
    return struct.pack("<HH", 4 + len(body), opcode) + body


def _me_input(opcode):
    return lambda a: _op(opcode, struct.pack("<BxH", _me(a), VIDEO_SOURCES[a["input"]]))


def _key_fixed(opcode, attr, signed):
    fmt = "<BB2xi" if signed else "<BB2xI"
    return lambda a: _op(opcode, struct.pack(fmt, _me(a), _key(a), _fixed(a[attr])))


ENCODERS = {
    "ProgramInput": _me_input(0x0002),
    "PreviewInput": _me_input(0x0003),
    "AutoTransition": lambda a: _op(0x0005, struct.pack("<B3x", _me(a))),
    "MacroSleep": lambda a: _op(0x0007, struct.pack("<H2x", int(a["frames"]))),
    "KeyFillInput": lambda a: _op(
        0x0026, struct.pack("<BBH", _me(a), _key(a), VIDEO_SOURCES[a["input"]])),
    "KeyOnAir": lambda a: _op(
        0x0027, struct.pack("<BBBx", _me(a), _key(a), _bool(a["onAir"]))),
    "DVEAndFlyKeyXSize": _key_fixed(0x0047, "xSize", True),
    "DVEAndFlyKeyYSize": _key_fixed(0x0048, "ySize", True),
    "DVEAndFlyKeyXPosition": _key_fixed(0x004A, "xPosition", True),
    "DVEAndFlyKeyYPosition": _key_fixed(0x004B, "yPosition", True),
    "DVEKeyBorderInnerWidth": _key_fixed(0x005F, "innerWidth", False),
    "TransitionSource": lambda a: _op(
        0x0084, struct.pack("<BxBx", _me(a), _layers(a["source"]))),
    "FairlightAudioMixerInputSourceInputGain": lambda a: _op(
        0x0147, struct.pack("<H2xQi", AUDIO_SOURCES[a["input"]], int(a["sourceId"]),
                            _fixed(a["gain"]))),
    "PreviewFollowsProgramOnNextAutoTransition": lambda a: _op(
        0x01C8, struct.pack("<B3x", _me(a))),
}


def encode_op(element):
    op_id = element.get("id")
    if op_id not in ENCODERS:
        raise SystemExit(f"Unsupported macro operation: {op_id}")
    try:
        return ENCODERS[op_id](element.attrib)
    except KeyError as missing:
        raise SystemExit(f"Operation {op_id}: unsupported value or missing attribute {missing}")


def load_xml(path):
    """Return {index: (name, description, [op bytes, ...])}."""
    macros = {}
    for macro in ET.parse(path).getroot().iter("Macro"):
        index = int(macro.get("index"))
        if index in macros:
            raise SystemExit(f"Macro index {index} appears twice in {path}")
        ops = [encode_op(op) for op in macro.iter("Op")]
        name = macro.get("name", "")[:MAX_NAME]
        macros[index] = (name, macro.get("description", ""), ops)
    return macros


def split_ops(data):
    ops, pos = [], 0
    while pos < len(data):
        (length,) = struct.unpack_from("<H", data, pos)
        if length < 4 or pos + length > len(data):
            raise ValueError(f"Bad macro op length {length} at offset {pos}")
        ops.append(data[pos:pos + length])
        pos += length
    return ops


# --------------------------------------------------------------------------
# Minimal ATEM network client (UDP, big-endian)
# --------------------------------------------------------------------------

FLAG_RELIABLE = 0x01
FLAG_HELLO = 0x02
FLAG_RESEND = 0x04
FLAG_ACK = 0x10


class AtemError(Exception):
    pass


class _Busy(Exception):
    """The switcher answered a transfer request with "try again"."""


class Atem:
    def __init__(self, host, timeout=5.0):
        self.addr = (host, ATEM_PORT)
        self.timeout = timeout
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.sock.settimeout(0.05)
        self.session = random.randint(1, 0x7FFF)
        self.local_id = 0          # last packet id we sent
        self.remote_id = 0         # last in-order packet id we received
        self.unacked = {}          # packet id -> (bytes, last send time)
        self.inbox = []            # received (name, payload) not yet consumed
        self.macros = {}           # index -> (name, description), from the state dump
        self.transfer_id = random.randint(1, 0x7000)

    def _header(self, flags, length, ack=0, packet_id=0):
        return struct.pack(">HHHHHH", (flags << 11) | length, self.session, ack, 0, 0, packet_id)

    def connect(self):
        hello = self._header(FLAG_HELLO, 20) + bytes([1, 0, 0, 0, 0, 0, 0, 0])
        deadline = time.time() + self.timeout
        while True:
            self.sock.sendto(hello, self.addr)
            try:
                data, _ = self.sock.recvfrom(2048)
            except socket.timeout:
                if time.time() > deadline:
                    raise AtemError(f"No answer from {self.addr[0]}")
                continue
            if len(data) >= 13 and (data[0] >> 3) & FLAG_HELLO:
                if data[12] != 2:
                    raise AtemError("Switcher refused the connection (too many clients?)")
                break
        self.sock.sendto(self._header(FLAG_ACK, 12), self.addr)
        self.wait_for("InCm")      # end of the initial state dump

    def close(self):
        self.sock.close()

    def _pump(self):
        """Receive at most one packet, ack it, and resend anything overdue."""
        now = time.time()
        for packet_id, (packet, sent) in list(self.unacked.items()):
            if now - sent > 0.25:
                flagged = bytes([packet[0] | (FLAG_RESEND << 3)]) + packet[1:]
                self.sock.sendto(flagged, self.addr)
                self.unacked[packet_id] = (packet, now)
        try:
            data, _ = self.sock.recvfrom(2048)
        except socket.timeout:
            return
        if len(data) < 12:
            return
        word, session, ack, _, _, packet_id = struct.unpack(">HHHHHH", data[:12])
        flags, length = word >> 11, word & 0x07FF
        if flags & FLAG_HELLO:
            return
        self.session = session
        if flags & FLAG_ACK:
            for sent_id in [i for i in self.unacked if ((ack - i) & 0x7FFF) < 0x4000]:
                del self.unacked[sent_id]
        if flags & FLAG_RELIABLE:
            if packet_id == ((self.remote_id + 1) & 0x7FFF):
                self.remote_id = packet_id
                self._parse(data[12:length])
            self.sock.sendto(self._header(FLAG_ACK, 12, ack=self.remote_id), self.addr)

    def _parse(self, body):
        pos = 0
        while pos + 8 <= len(body):
            (length,) = struct.unpack_from(">H", body, pos)
            if length < 8:
                break
            name = body[pos + 4:pos + 8].decode("ascii", "replace")
            payload = body[pos + 8:pos + length]
            if name == "MPrp":
                self._macro_properties(payload)
            self.inbox.append((name, payload))
            pos += length

    def _macro_properties(self, payload):
        index, used, _, name_len, desc_len = struct.unpack_from(">HBBHH", payload)
        if used:
            name = payload[8:8 + name_len].decode("utf-8", "replace")
            desc = payload[8 + name_len:8 + name_len + desc_len].decode("utf-8", "replace")
            self.macros[index] = (name, desc)
        else:
            self.macros.pop(index, None)

    def send(self, *commands):
        """Send commands as one reliable packet. Each is (name, payload)."""
        body = b""
        for name, payload in commands:
            body += struct.pack(">HH4s", 8 + len(payload), 0, name.encode()) + payload
        self.local_id = (self.local_id + 1) & 0x7FFF
        packet = self._header(FLAG_RELIABLE, 12 + len(body), packet_id=self.local_id) + body
        self.sock.sendto(packet, self.addr)
        self.unacked[self.local_id] = (packet, time.time())

    def wait_for(self, *names, match=None):
        """Return the next received command with one of these names."""
        deadline = time.time() + self.timeout
        while True:
            for i, (name, payload) in enumerate(self.inbox):
                if name in names and (match is None or match(name, payload)):
                    del self.inbox[:i + 1]
                    return name, payload
            self.inbox = [c for c in self.inbox if c[0].startswith("FT")]
            if time.time() > deadline:
                raise AtemError(f"Timed out waiting for {'/'.join(names)}")
            self._pump()

    def flush(self):
        deadline = time.time() + self.timeout
        while self.unacked:
            if time.time() > deadline:
                raise AtemError("Switcher did not acknowledge the last packet")
            self._pump()

    # ---- macro transfers --------------------------------------------------

    def _next_transfer(self):
        self.transfer_id = (self.transfer_id + 1) & 0x7FFF
        tid = self.transfer_id
        return tid, lambda _name, payload: struct.unpack_from(">H", payload)[0] == tid

    def _retry(self, transfer, *args):
        """Run a transfer, retrying while the switcher answers "try again"."""
        for _ in range(20):
            try:
                return transfer(*args)
            except _Busy:
                end = time.time() + 0.5
                while time.time() < end:
                    self._pump()
        raise AtemError("Switcher stayed busy; try again in a moment")

    def download_macro(self, index):
        """Return the macro's raw bytes, or None if the slot is empty."""
        return self._retry(self._download_macro, index)

    def upload_macro(self, index, name, description, ops):
        self._retry(self._upload_macro, index, name, description, ops)

    def _download_macro(self, index):
        tid, mine = self._next_transfer()
        self.send(("FTSU", struct.pack(">HHHHHH", tid, MACRO_STORE, 0, index, 0x03FE, 0x6411)))
        data = b""
        while True:
            name, payload = self.wait_for("FTDa", "FTDC", "FTDE", match=mine)
            if name == "FTDa":
                (size,) = struct.unpack_from(">H", payload, 2)
                data += payload[4:4 + size]
                self.send(("FTUA", struct.pack(">HBx", tid, index)))
            elif name == "FTDC":
                return data
            else:
                if payload[2] == 2:     # not found
                    return None
                if payload[2] == 1:
                    raise _Busy()
                raise AtemError(f"Download of macro {index} failed (error {payload[2]})")

    def _upload_macro(self, index, name, description, ops):
        data = b"".join(ops)
        tid, mine = self._next_transfer()
        self.send(("FTSD", struct.pack(">HHHHiHH", tid, MACRO_STORE, 0, index, len(data), 0x0300, 0)))
        reply, payload = self.wait_for("FTCD", "FTDE", match=mine)
        if reply == "FTDE":
            if payload[2] == 1:
                raise _Busy()
            raise AtemError(f"Switcher rejected upload of macro {index} (error {payload[2]})")
        chunk_size = struct.unpack_from(">H", payload, 6)[0] - 4
        description_cmd = struct.pack(
            ">H64s128s16s2x", tid, name.encode()[:63], description.encode()[:127], bytes(16))
        self.send(("FTFD", description_cmd))
        chunk = b""
        for op in ops:                  # never split an operation across chunks
            if chunk and len(chunk) + len(op) > chunk_size:
                self.send(("FTDa", struct.pack(">HH", tid, len(chunk)) + chunk))
                chunk = b""
            chunk += op
        if chunk:
            self.send(("FTDa", struct.pack(">HH", tid, len(chunk)) + chunk))
        reply, payload = self.wait_for("FTDC", "FTDE", match=mine)
        if reply == "FTDE":
            raise AtemError(f"Upload of macro {index} failed (error {payload[2]})")
        self.flush()


# --------------------------------------------------------------------------
# Commands
# --------------------------------------------------------------------------

def hexdump(ops):
    return "\n".join("    " + op.hex(" ") for op in ops)


def cmd_encode(args):
    for index, (name, _desc, ops) in sorted(load_xml(args.xml).items()):
        print(f"[{index}] {name}  ({sum(map(len, ops))} bytes)")
        print(hexdump(ops))


def cmd_download(args):
    atem = Atem(args.host)
    atem.connect()
    try:
        for index, (name, _desc) in sorted(atem.macros.items()):
            data = atem.download_macro(index)
            print(f"[{index}] {name}  ({len(data or b'')} bytes)")
            print(hexdump(split_ops(data or b"")))
    finally:
        atem.close()


def compare(atem, macros):
    """Return the indexes whose name or operations differ on the switcher."""
    different = []
    for index, (name, desc, ops) in sorted(macros.items()):
        on_device = atem.macros.get(index)
        data = atem.download_macro(index) if on_device else None
        if on_device == (name, desc) and data == b"".join(ops):
            print(f"  [{index}] {name}: identical")
            continue
        different.append(index)
        if on_device is None:
            print(f"  [{index}] {name}: not on switcher")
        elif data != b"".join(ops):
            print(f"  [{index}] {name}: operations differ")
            if args_verbose:
                print("   switcher:\n" + hexdump(split_ops(data or b"")))
                print("   xml:\n" + hexdump(ops))
        else:
            print(f"  [{index}] {name}: name differs (switcher has {on_device[0]!r})")
    extra = sorted(set(atem.macros) - set(macros))
    for index in extra:
        print(f"  [{index}] {atem.macros[index][0]}: on switcher only (left alone)")
    return different


args_verbose = False


def cmd_verify(args):
    macros = load_xml(args.xml)
    atem = Atem(args.host)
    atem.connect()
    try:
        different = compare(atem, macros)
    finally:
        atem.close()
    print(f"{len(macros) - len(different)} identical, {len(different)} different")
    return 1 if different else 0


def cmd_upload(args):
    macros = load_xml(args.xml)
    atem = Atem(args.host)
    atem.connect()
    try:
        print("Before:")
        todo = compare(atem, macros)
        if args.only is not None:
            todo = [i for i in todo if i in args.only]
        if not todo:
            print("Nothing to upload.")
            return 0
        if args.dry_run:
            print(f"Dry run: would upload {todo}")
            return 0
        for index in todo:
            name, desc, ops = macros[index]
            atem.upload_macro(index, name, desc, ops)
            print(f"Uploaded [{index}] {name}")
        time.sleep(0.5)
        print("After:")
        failed = [i for i in compare(atem, macros) if i in todo]
    finally:
        atem.close()
    if failed:
        print(f"FAILED to verify: {failed}")
        return 1
    print("All uploaded macros verified.")
    return 0


def main():
    global args_verbose
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)

    p = sub.add_parser("encode", help="show the binary encoding of an XML file (offline)")
    p.add_argument("xml")
    p.set_defaults(func=cmd_encode)

    p = sub.add_parser("download", help="print the macros stored on the switcher")
    p.add_argument("--host", required=True)
    p.set_defaults(func=cmd_download)

    p = sub.add_parser("verify", help="compare an XML file against the switcher")
    p.add_argument("xml")
    p.add_argument("--host", required=True)
    p.add_argument("-v", "--verbose", action="store_true", help="show differing bytes")
    p.set_defaults(func=cmd_verify)

    p = sub.add_parser("upload", help="write changed macros to the switcher")
    p.add_argument("xml")
    p.add_argument("--host", required=True)
    p.add_argument("--only", type=int, nargs="+", metavar="INDEX",
                   help="limit the upload to these macro indexes")
    p.add_argument("--dry-run", action="store_true", help="show what would change")
    p.add_argument("-v", "--verbose", action="store_true", help="show differing bytes")
    p.set_defaults(func=cmd_upload)

    args = parser.parse_args()
    args_verbose = getattr(args, "verbose", False)
    try:
        sys.exit(args.func(args) or 0)
    except AtemError as error:
        sys.exit(f"Error: {error}")


if __name__ == "__main__":
    main()
