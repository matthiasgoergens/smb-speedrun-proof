# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare first floor contact with skipping it in isolated NTSC calls."""

import argparse
from collections import Counter
import hashlib
from pathlib import Path
import sys

from check_bump_fall import call
from check_dry_history import CLASSES, speed
from check_impede import Memory, PRG_DIGEST
from check_wall_coin import CoinCPU, frames, read_rom


def height(m):
    return m[0xce]*256 + m[0x416]


def approach(cpu, saved, kind, hold):
    m = cpu.memory
    m[:2048] = bytes(2048)
    cpu.sp, cpu.x, cpu.p = 0xfd, 0, cpu.UNUSED
    m[0x71a:0x71e] = [1, 2, 85, 84]
    m[0x755], m[14], m[0x754], m[0x74e] = 128, 8, 1, 1
    m[0x6d], m[0x86], m[0x45], m[0x33], m[0x490] = 1, 210, 2, 1, 255
    m[0xb5], m[0xce], m[0x416] = 1, 176, 255
    m[10], m[0x700] = 128, saved
    call(cpu, 0xb450, 0xb51c)
    v, first, fall = CLASSES[kind]
    y = 176*256
    if (height(m), speed(m), m[0x709], m[0x70a]) != (y, v, first, fall):
        raise ValueError(("launch", kind, hold))
    for i in range(90):
        m[13], m[10] = m[10], 128 if i < hold else 0
        call(cpu, 0xb376 if i else 0xb3ac)
        g = first if v < 0 and i < hold else fall
        y, v = y+v, v+g
        if v >= 1024 and v % 256 >= 128:
            v = 1024
        if (height(m), speed(m), m[0x709]) != (y, v, g):
            raise ValueError((kind, hold, i, height(m), speed(m), m[0x709], y, v, g))
        if y >= 176*256:
            return i+1
    raise ValueError(("no return", kind, hold))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    tiles = list(frames(prg, bytes(2048)))[30][1]
    counts = Counter()
    controls = set()
    print("class hold age raw_y frac speed floor landing_v next_y dx".replace(" ", "\t"))
    for kind, saved in (("slow", 0), ("medium", 16), ("fast", 25)):
        for hold in range(1, 33):
            for floor in (0, 1):
                cpu = CoinCPU(memory=Memory(prg))
                cpu.tiles, cpu.coin, cpu.floor, cpu.trace = tiles, 0, floor, []
                age = approach(cpu, saved, kind, hold)
                m = cpu.memory
                y, frac, v = m[0xce], m[0x416], speed(m)
                if y > 180:
                    raise ValueError(("deep", kind, hold, y))
                call(cpu, 0xdc64)
                w = speed(m)
                if (w, m[0xce], m[0x86]) != (0 if floor else v, 176 if floor else y, 210):
                    raise ValueError(("contact", kind, hold, floor, w, m[0xce], m[0x86]))
                # Force an extra gravity call even after a snap. The second
                # probe always has floor, including the missing-floor control.
                cpu.floor = 1
                call(cpu, 0xbf59)
                raw = m[0xce]
                call(cpu, 0xdc64)
                dx = m[0x86]-210
                print(kind, hold, age, y, frac, v, floor, w, raw, dx, sep="\t")
                if dx != int(raw >= 181) or (floor and dx):
                    raise ValueError(("push", kind, hold, floor, raw, dx))
                counts[floor, "cases"] += 1
                counts[floor, "pushes"] += dx
                if y == 176:
                    counts[floor, "edge pushes"] += dx
                    if dx:
                        controls.add((kind, hold, age, frac, v))
    print(dict(counts), file=sys.stderr)
    expected = {
        ("slow", 15, 38, 240, 1136), ("slow", 21, 44, 144, 1136),
        ("slow", 22, 45, 240, 1136), ("medium", 10, 35, 182, 1120),
        ("medium", 31, 55, 216, 1120),
    }
    if controls != expected or counts[0, "pushes"] != 73:
        raise ValueError(("changed controls", controls))


if __name__ == "__main__":
    main()
