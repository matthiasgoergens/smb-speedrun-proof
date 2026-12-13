# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare packed vertical flight to the NTSC gravity routine, without a movie."""

import argparse
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_raised_turns import run_to
from prove_accel import PRG_DIGEST
from replay import read_rom


CLASSES = {"slow": (-1024, 32, 112), "medium": (-1024, 30, 96), "fast": (-1280, 40, 144)}


def check(cpu, kind, origin, hold):
    m = cpu.memory
    m[:2048] = bytes(2048)
    v, rising, falling = CLASSES[kind]
    y = 256*origin
    m[0xb5], m[0xce], m[0x9f] = 1, origin, (v//256) % 256
    streak = 0
    for tick in range(1, 65):
        gravity = rising if tick <= hold and v < 0 else falling
        m[0x709] = gravity
        cpu.pc, cpu.sp, cpu.p = 0xbf4d, 0xfd, cpu.UNUSED
        cpu.stPushWord(0x7fff)
        run_to(cpu, 0x8000)
        y += v
        v += gravity
        if v >= 1024 and v % 256 >= 128:
            v = 1024
        actual_y = 65536*(m[0xb5]-1) + 256*m[0xce] + m[0x416]
        actual_v = 256*((m[0x9f]+128) % 256-128) + m[0x433]
        fixture = kind, origin, hold, tick
        if (actual_y, actual_v, cpu.sp) != (y, v, 0xfd):
            raise ValueError(("gravity", fixture, actual_y, actual_v, y, v, cpu.sp))
        inside = actual_v >= 0 and actual_y >= 117*256 and actual_y % 4096 >= 1280
        streak = streak+1 if inside else 0
        print(*fixture, gravity, y, v, streak)
        if streak >= 9:
            yield kind, origin, hold, tick-8


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    print("class origin hold tick gravity y v streak")
    found = []
    for case in product(CLASSES, range(116, 188), range(1, 33)):
        found.extend(check(cpu, *case))
    if found != [("medium", 186, 28, 30), ("medium", 187, 31, 32)]:
        raise ValueError(("nine probes", found))
    print(found, file=sys.stderr)


if __name__ == "__main__":
    main()
