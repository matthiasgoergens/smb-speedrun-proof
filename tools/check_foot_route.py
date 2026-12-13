# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the direct NTSC foot path from $DCF6 with synthetic tile pairs."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


EXITS = {0xdd5a, 0xdd5e, 0xdd44, 0xde05, 0xde0e, 0xdf4b}
VERTICAL = (0xce, 0x416, 0x9f, 0x433)


def observe(cpu, left, right, y, speed, spring, direction):
    m = cpu.memory
    m[:2048] = bytes(2048)
    m[0x6d], m[0x86], m[0xeb] = 1, 469-256, 14
    m[0x45], m[0x70e] = direction, spring
    m[0xce], m[0x416], m[0x9f], m[0x433] = y, left ^ 0xff, speed % 256, right ^ 0x80
    cell = 0x64d + 16*((y-112)//16)
    m[cell], m[cell+1] = left, right
    vertical = tuple(m[a] for a in VERTICAL)
    cpu.pc, cpu.sp, cpu.p = 0xdcf6, 0xfd, cpu.UNUSED
    cpu.a, cpu.x, cpu.y = 0xf1, 0, 0xab
    cpu.stPushWord(0x7fff)
    tiles = []
    exit_pc = group = None
    for _ in range(1024):
        if cpu.pc == 0xe421:
            if cpu.x != 0 or m[0x100 + ((cpu.sp+1) % 256)] != 0:
                raise ValueError(("probe selector", cpu.x, cpu.sp))
            tiles.append(m[3])
        if cpu.pc in EXITS:
            exit_pc, group = cpu.pc, cpu.x
            if tuple(m[a] for a in VERTICAL) != vertical or m[4] != y % 16:
                raise ValueError(("exit state", exit_pc, m[4], vertical))
            if tiles != ([left] if left in (0xc2, 0xc3) else [left, right]):
                raise ValueError(("tiles", tiles, left, right))
            if exit_pc != 0xdf4b:
                return exit_pc, group, len(tiles), 0
            if speed < 0 or y % 16 < 5 or spring or m[0] != direction:
                raise ValueError(("direct gates", speed, y, spring, m[0]))
        if cpu.pc == 0x8000:
            dx = 256*m[0x6d] + m[0x86] - 469
            if exit_pc != 0xdf4b or cpu.sp != 0xfd or dx != (1 if direction == 2 else -1):
                raise ValueError(("wall return", exit_pc, cpu.sp, dx))
            if tuple(m[a] for a in VERTICAL) != vertical:
                raise ValueError(("vertical change", vertical))
            return exit_pc, group, len(tiles), dx
        cpu.step()
    raise ValueError(("missed exit", cpu.pc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    exits, groups = Counter(), Counter()
    print("left right y speed spring direction exit group probes dx")
    pairs = sorted({pair for tile in range(256) for base in (0, 0x52)
                    for pair in ((tile, base), (base, tile))})
    for (left, right), y, speed, spring, direction in product(
            pairs, (116, 117, 127, 128), (-1, 0, 4), (0, 1), (1, 2)):
        fixture = left, right, y, speed, spring, direction
        try:
            pc, group, probes, dx = observe(cpu, *fixture)
        except ValueError as error:
            raise ValueError(fixture) from error
        print(*fixture, hex(pc), group, probes, dx)
        exits[hex(pc)] += 1
        if pc == 0xdf4b:
            groups[group] += 1
        if left == 0 and right == 0x52 and speed == 0 and not spring:
            if pc != (0xdd44 if y % 16 < 5 else 0xdf4b):
                raise ValueError(("control", fixture, pc))
    if set(exits) != set(map(hex, EXITS)) or set(groups) != set(range(4)):
        raise ValueError(("coverage", exits, groups))
    print(exits, groups, file=sys.stderr)


if __name__ == "__main__":
    main()
