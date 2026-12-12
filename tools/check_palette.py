# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare palette rotation writes on the NTSC PRG across both byte inputs."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from check_head_writes import Memory, MPU
from prove_accel import PRG_DIGEST
from replay import read_rom


def observe(cpu, frame, cursor, area, phase):
    ram = cpu.memory
    ram.pc = None
    ram.writes.clear()
    ram[9], ram[0x300], ram[0x74E], ram[0x6D4] = frame, cursor, area, phase
    cpu.pc, cpu.sp, cpu.p = 0x89E1, 0xFD, cpu.UNUSED
    cpu.a, cpu.x, cpu.y = 0xFF, 0xFF, 0xFF
    cpu.stPushWord(0x7FFF)
    for _ in range(128):
        ram.pc = cpu.pc
        cpu.step()
        if cpu.pc == 0x8000 and cpu.sp == 0xFD:
            return ram[0x300], [(bus, value) for _, bus, _, value, _ in ram.writes]
    raise ValueError((frame, cursor, area, phase, cpu.pc))


def expected(ram, frame, cursor, area, phase):
    if frame % 8 or cursor > 48:
        return cursor, []
    base = 0x301 + cursor
    writes = [(base + i, ram[0x89C9 + i]) for i in range(8)]
    writes.append((0, 3))
    for i in range(4):
        writes.extend([(base + 3 + i, ram[0x89D1 + area * 4 + i]), (0, (2 - i) % 256)])
    writes.extend([(base + 4, ram[0x89C3 + phase]), (0x300, cursor + 7), (0x6D4, phase + 1)])
    if phase == 5:
        writes.append((0x6D4, 0))
    return cursor + 7, writes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    cpu = MPU(memory=Memory(prg))
    counts = Counter()
    print("frame cursor area phase result writes")
    for frame, cursor in product(range(256), repeat=2):
        case = frame, cursor, (frame >> 3) % 4, cursor % 6
        result = observe(cpu, *case)
        print(*case, result[0], *result[1])
        if result != expected(cpu.memory, *case):
            raise ValueError((case, result, expected(cpu.memory, *case)))
        counts["wrote" if result[1] else "skipped"] += 1
    cpu.memory.data[0x89EB] = 50
    if observe(cpu, 0, 49, 0, 0)[0] != 56:
        raise ValueError("missed raised cursor threshold")
    print(dict(counts), file=sys.stderr)


if __name__ == "__main__":
    main()
