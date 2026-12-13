# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Run the NTSC cartridge continuously from saved pad to the foot decision."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
from random import Random
import sys

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


def vertical(m):
    return 256*m[0xce]+m[0x416], 256*m[0x9f]+m[0x433]


def setup(cpu, rng, pad, state, height, speed, tile):
    m = cpu.memory
    m[:2048] = rng.randbytes(2048)
    cpu.pc, cpu.sp = 0xb0e9, 0xfd
    cpu.a, cpu.x, cpu.y, cpu.p = rng.randbytes(4)
    cpu.p &= ~cpu.DECIMAL
    m[0x500:0x6a0] = bytes([tile])*0x1a0
    m[0x6d], m[0x86], m[0xb5], m[0xce] = 1, 213, 1, height
    m[0x71a:0x71e] = [1, 2, 85, 84]
    m[0x723], m[0x755], m[0x785], m[0x3a1] = 0, 128, 0, 0
    m[0x716], m[14], m[0x704], m[0x1d] = 0, 8, 0, state
    m[0x714], m[0x754], m[0x784], m[0x74e] = 0, 1, 1, 1
    m[0x70b], m[0x70e], m[0x6fc], m[0x490] = 0, 0, pad, 255
    m[0x57], m[0x700], m[0x45], m[0x33] = 0, 0, 1, 1
    rate = 96 if speed == 0 else 144
    m[0x9f], m[0x433], m[0x70a] = speed//256, speed % 256, rate
    return rate


def trial(cpu, rng, pad, state, height, speed, tile):
    rate = setup(cpu, rng, pad, state, height, speed, tile)
    m = cpu.memory
    start = vertical(m)
    pos = start[0] + speed
    w = speed + rate
    if w >= 1024 and w % 256 >= 128:
        w = 1024
    expected = 0xdd5e if not tile else (0xdd44 if pos % 4096 < 1280 else 0xdf4b)
    route = []
    wall = False
    for _ in range(1536):
        pc = cpu.pc
        if pc in (0xb33e, 0xb376, 0xb36d, 0xbf59, 0xb12e, 0xdcf6):
            route.append(pc)
            target = (pos, w) if pc in (0xb12e, 0xdcf6) else start
            if vertical(m) != target or m[0x70a] != rate:
                raise ValueError(("state", hex(pc), target, vertical(m), m[0x70a]))
        if pc in (0xdd5e, 0xdd44, 0xdd5a, 0xde05, 0xde0e, 0xdf4b):
            if pc != expected or vertical(m) != (pos, w):
                raise ValueError(("exit", hex(pc), hex(expected), vertical(m), pos, w))
            if route != [0xb33e, 0xb376 if state == 1 else 0xb36d, 0xbf59, 0xb12e, 0xdcf6]:
                raise ValueError(("route", route))
            wall = pc == 0xdf4b
            if not wall:
                return start[0], rate, pos, w, hex(pc)
        if pc == 0xb15d:
            if not wall or cpu.sp != 0xfd or vertical(m) != (pos, w):
                raise ValueError(("return", wall, cpu.sp, vertical(m)))
            return start[0], rate, pos, w, hex(expected)
        cpu.step()
    raise ValueError(("no exit", hex(cpu.pc)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--seed", type=int, default=0xdcf6)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rng = Random(args.seed)
    counts = Counter()
    print("seed pad state height speed tile start rate pos w exit")
    for fixture in product(range(256), (1, 2), range(112, 128), (0, 1392, 1551), (0, 0x52)):
        try:
            result = trial(cpu, rng, *fixture)
        except ValueError as error:
            raise ValueError((args.seed, fixture)) from error
        print(args.seed, *fixture, *result)
        counts[result[-1]] += 1
    print(counts, file=sys.stderr)


if __name__ == "__main__":
    main()
