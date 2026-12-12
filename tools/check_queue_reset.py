# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the post-UpdateScreen reset segment on the NTSC cartridge."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from check_head_writes import Memory, MPU
from prove_accel import PRG_DIGEST
from replay import read_rom


def observe(cpu, control, primary, secondary):
    ram = cpu.memory
    ram.reset()
    ram[0x773] = control
    ram[0x300], ram[0x301] = primary, 0xAB
    ram[0x340], ram[0x341] = secondary, 0xCD
    cpu.pc, cpu.sp, cpu.p = 0x80C6, 0xFD, cpu.UNUSED
    cpu.a, cpu.x, cpu.y = 0xFF, 0xFF, 0xFF
    for _ in range(10):
        ram.pc = cpu.pc
        cpu.step()
        if cpu.pc == 0x80DE:
            return [(bus, value) for _, bus, _, value, _ in ram.writes]
    raise ValueError((control, primary, secondary, cpu.pc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    cpu = MPU(memory=Memory(prg))
    counts = Counter()
    print("control primary secondary writes")
    for case in product(range(256), (0, 255), (0, 255)):
        base = 0x340 if case[0] == 6 else 0x300
        writes = observe(cpu, *case)
        print(*case, *writes)
        if writes != [(base, 0), (base + 1, 0), (0x773, 0)]:
            raise ValueError((case, writes))
        counts[hex(base)] += 1
    cpu.memory.data[0x8081] = 0
    if observe(cpu, 6, 255, 255)[0] != (0x300, 0):
        raise ValueError("missed altered buffer selection")
    print(dict(counts), file=sys.stderr)


if __name__ == "__main__":
    main()
