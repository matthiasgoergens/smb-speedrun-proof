# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check status writer addresses, width selection and cursor wrap in py65."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from check_head_writes import Memory, MPU
from prove_accel import PRG_DIGEST
from replay import read_rom


def observe(cpu, selector, offset):
    ram = cpu.memory
    ram.pc = None
    ram.writes.clear()
    ram[0x300] = offset
    cpu.pc, cpu.sp, cpu.p = 0x8F11, 0xFD, cpu.UNUSED
    cpu.a, cpu.x, cpu.y = selector, 0xFF, 0xFF
    cpu.stPushWord(0x7FFF)
    for _ in range(128):
        ram.pc = cpu.pc
        cpu.step()
        if cpu.pc == 0x8000 and cpu.sp == 0xFD:
            addresses = [bus for _, bus, _, _, _ in ram.writes if bus >= 0x300]
            return addresses, ram[0x300]
    raise ValueError((selector, offset, cpu.pc))


def expected(selector, offset):
    field = (selector + 1) % 16
    if field >= 6:
        return [], offset
    width = (6, 6, 6, 2, 2, 3)[field]
    header = [0x301 + offset + i for i in range(3)]
    body = [0x304 + (offset + i) % 256 for i in range(width + 1)]
    return header + body + [0x300], (offset + width + 3) % 256


def leading(cpu, offset, value):
    ram = cpu.memory
    ram.pc = None
    ram.writes.clear()
    ram[0x2FB + offset] = value
    # At five these cells coincide. Only a nonzero read is possible.
    ram[0x300] = offset
    cpu.pc, cpu.sp, cpu.p = 0xBC39, 0xFD, cpu.UNUSED
    for _ in range(5):
        ram.pc = cpu.pc
        cpu.step()
        if cpu.pc == 0xBC46:
            return [(bus, b) for _, bus, _, b, _ in ram.writes], ram[0x300]
    raise ValueError((offset, value, cpu.pc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    cpu = MPU(memory=Memory(prg))
    counts = Counter()
    print("selector offset cursor addresses")
    for selector, offset in product(range(256), repeat=2):
        addresses, cursor = observe(cpu, selector, offset)
        print(selector, offset, cursor, *map(hex, addresses))
        if (addresses, cursor) != expected(selector, offset):
            raise ValueError((selector, offset, addresses, cursor))
        counts["accepted" if addresses else "skipped"] += 1
        counts["wrapped"] += int(cursor < offset)
    print("offset value cursor writes")
    for offset in range(256):
        for value in ([5] if offset == 5 else [0, 1]):
            writes, cursor = leading(cpu, offset, value)
            print(offset, value, cursor, *writes)
            if cursor != offset or writes != ([] if value else [(0x2FB + offset, 36)]):
                raise ValueError((offset, value, cursor, writes))
            counts["blank" if writes else "unchanged"] += 1
    cpu.memory.data[0xBC3D] = 0xFA
    cpu.memory[0x2FF] = 0
    if leading(cpu, 5, 5) != ([(0x300, 36)], 36):
        raise ValueError("missed cursor alias after moving the read")
    cpu.memory.data[0x8EF5] = 7
    if observe(cpu, 255, 0) == expected(255, 0):
        raise ValueError("missed altered width")
    print(dict(counts), file=sys.stderr)


if __name__ == "__main__":
    main()
