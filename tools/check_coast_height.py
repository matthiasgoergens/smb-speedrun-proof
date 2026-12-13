# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check vertical movement and the two contact bands in NTSC 4-2.

Use a QuickNES snapshot as a map fixture. The prescribed register and
position combinations are independent of the movie's inputs.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_coast_side import snapshot
from check_raised_turns import run_to
from prove_accel import PRG_DIGEST
from replay import read_rom


def background(cpu, ram, pixel, y, vy, speed, coin, brick, slot=0, timer=0):
    m = cpu.memory
    m[:2048] = ram
    m[0x67d], m[0x60d], m[0x3ee], m[0x784] = coin, brick, slot, timer
    m[0x86], m[0x45], m[0x9f], m[0xce], m[0x57] = pixel-256, 1, vy, y, speed
    cpu.pc, cpu.sp, cpu.x, cpu.p = 0xdc64, 0xfd, 0, cpu.UNUSED
    cpu.stPushWord(0x7fff)
    for _ in range(1500):
        if cpu.pc == 0x8000 and cpu.sp == 0xfd:
            return 256*m[0x6d]+m[0x86]-pixel, m[0xce], m[0x9f], m[0x60d]
        cpu.step()
    raise ValueError(("background", hex(cpu.pc), cpu.sp))


def check_flights(cpu):
    m = cpu.memory
    overshoots = []
    for hold in range(1, 33):
        m[0xb5], m[0xce], m[0x416] = 1, 176, 0
        m[0x9f], m[0x433] = 251, 0
        m[0x747], m[0x70e] = 0, 0
        y, v = 432*256, -1280
        for tick in range(60):
            if v > 1280:
                overshoots.append((hold, tick, v, y % 256))
            if not -1280 <= v or v + y % 256 >= 1536:
                raise ValueError(("flight bound", hold, tick, y, v))
            m[0x709] = 40 if tick < hold else 144
            cpu.pc, cpu.sp, cpu.p = 0xbf4d, 0xfd, cpu.UNUSED
            cpu.stPushWord(0x7fff)
            run_to(cpu, 0x8000)
            y += v
            v += m[0x709]
            if v >= 1024 and v % 256 >= 128:
                v = 1024
            pos = 65536*m[0xb5] + 256*m[0xce] + m[0x416]
            vel = 256*((m[0x9f]+128) % 256-128) + m[0x433]
            print("flight", hold, tick, pos, vel)
            if (pos, vel, cpu.sp) != (y, v, 0xfd):
                raise ValueError(("flight", hold, tick, y, v, pos, vel))
    if overshoots != [(3, 20, 1288, 240), (21, 33, 1288, 80)]:
        raise ValueError(("overshoots", overshoots))
    for frac in (247, 248):
        m[0xce], m[0x416], m[0x9f], m[0x433] = 175, frac, 5, 8
        cpu.pc, cpu.sp, cpu.x, cpu.p = 0xbfd7, 0xfd, 0, cpu.UNUSED
        run_to(cpu, 0xbfef)
        print("carry", frac, m[0xce], m[0x416])
        if m[0xce] != (180 if frac == 247 else 181):
            raise ValueError(("carry", frac, m[0xce]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    ram = snapshot(args.core, rom, args.maru)
    cpu = MPU()
    m = cpu.memory
    m[0x8000:] = prg

    check_flights(cpu)
    for y, frac, v in product((73, 176), (0, 1, 127, 128, 255), range(-1280, 1281)):
        m[0xce], m[0x416], m[0x9f], m[0x433] = y, frac, (v//256) % 256, v % 256
        cpu.pc, cpu.sp, cpu.x, cpu.p = 0xbfd7, 0xfd, 0, cpu.UNUSED
        run_to(cpu, 0xbfef)
        print("move", y, frac, v, m[0xce], m[0x416])
        if 256*m[0xce]+m[0x416] != 256*y+frac+v:
            raise ValueError(("adder", y, frac, v))

    for case in product((467, 468, 470), range(256), (0, 255), (40,), (0, 194), (82,)):
        out = background(cpu, ram, *case)
        print("approach", *case, *out)
        x, y, vy, _, coin, _ = case
        if x == 467 and y == 170 and out[0] != (0 if coin else -1):
            raise ValueError(("coin", case, out))

    for case in product(range(464, 472), range(160, 165), (0, 255), (0, 40), (0, 194)):
        x, y, vy, speed, coin = case
        out = background(cpu, ram, *case, 82)
        print("pickup", *case, *out, m[0x67d])
        if m[0x67d] or (coin and out[:2] != (0, y)):
            raise ValueError(("pickup", case, out, m[0x67d]))

    for case in product(range(464, 472), (*range(73, 78), *range(176, 181)),
                        (0, 255), (0,), (0, 194), (82, 35, 0), (0, 1), (0, 1)):
        dx, end, after, tile = background(cpu, ram, *case)
        print("contact", *case, dx, end, after, tile)
        _, y, vy, _, coin, brick, _, _ = case
        if y < 78 and (end != y or (after < 128) != (brick != 0 or vy == 0)):
            raise ValueError(("head", case, end, after))
        if y >= 176 and vy == 0 and end != (y if coin else 176):
            raise ValueError(("floor", case, end))


if __name__ == "__main__":
    main()
