# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check both NTSC block renderer callers, including cursor wrap."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from check_head_writes import Memory, MPU
from prove_accel import PRG_DIGEST
from replay import read_rom


FIXED = 0x8A4D
QUEUED = 0x8A6B


def observe(cpu, entry, offset, area, low):
    ram = cpu.memory
    ram.reset()
    ram[0x300], ram[0x74E] = offset, area
    ram[6], ram[7], ram[2] = low, 5, 0x30
    cpu.pc, cpu.sp, cpu.p = entry, 0xFD, cpu.UNUSED
    cpu.a, cpu.x, cpu.y = 0xFF, 0xFF, 0xFF
    cpu.stPushWord(0x7FFF)
    restored = None
    for _ in range(128):
        ram.pc = cpu.pc
        if cpu.pc == 0x8B07:
            restored = cpu.y
        cpu.step()
        if cpu.pc == 0x8000 and cpu.sp == 0xFD:
            addresses = [bus for _, bus, _, _, _ in ram.writes if 0x300 <= bus < 0x500]
            return restored, cpu.y, ram[0x300], addresses
    raise ValueError((entry, offset, area, low, cpu.pc))


def expected(entry, offset):
    y = 65 if entry == FIXED else (offset + 1) % 256
    addresses = [0x300 + y + i for i in (3, 4, 8, 9, 1, 6, 0, 5, 2, 7, 10)]
    if entry == FIXED:
        return y, y, offset, addresses
    return y, offset, (offset + 10) % 256, addresses + [0x300]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    cpu = MPU(memory=Memory(prg))
    counts = Counter()
    print("entry offset area low restored_y final_y cursor addresses")
    for case in product((FIXED, QUEUED), range(256), range(4), (0, 0xD0)):
        entry, offset, area, low = case
        result = observe(cpu, *case)
        print(hex(entry), offset, area, low, *result[:3], *map(hex, result[3]))
        if result != expected(entry, offset):
            raise ValueError((case, result, expected(entry, offset)))
        counts[hex(entry)] += 1
        counts["aliased"] += int(result[3].count(0x300) > 1)
        counts["wrapped"] += int(result[2] < offset)
    cpu.memory.data[0x8ACC] = 2
    if observe(cpu, QUEUED, 0, 0, 0) == expected(QUEUED, 0):
        raise ValueError("missed corrupted Y reload")
    print(dict(counts), file=sys.stderr)


if __name__ == "__main__":
    main()
