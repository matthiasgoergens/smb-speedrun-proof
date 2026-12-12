# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare the parser projection with py65 and explicit helper stubs."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from prove_accel import PRG_DIGEST
from replay import read_rom


COLUMN, RENDER, CORE, ATTR = 0x92DB, 0x88AE, 0x93FC, 0x896A
TASKS = (COLUMN, RENDER, RENDER, CORE) * 2


def expected(task, scroll, ctrl, helper):
    if ctrl == 6 or (task == 0 and not 32 <= scroll < 160):
        return task, ctrl, 0, False
    index = (task - 1) % 8
    dest = TASKS[index]
    return index, ctrl if index == 4 else helper, dest, index == 0


def observe(cpu, task, scroll, ctrl, helper):
    ram = cpu.memory
    ram[0x71F], ram[0x73D], ram[0x773] = task, scroll, ctrl
    ram[0x726] = scroll & 15
    cpu.pc, cpu.sp, cpu.p = 0xAF6F, 0xFD, cpu.UNUSED
    cpu.a, cpu.x, cpu.y = 0xFF, 0xFF, 0xFF
    cpu.stPushWord(0x7FFF)
    dest = 0
    attr = False
    for _ in range(80):
        if cpu.pc in TASKS:
            dest = cpu.pc
        if cpu.pc in (RENDER, CORE, ATTR):
            ram[0x773] = helper
            attr = cpu.pc == ATTR
        cpu.step()
        if cpu.pc == 0x8000 and cpu.sp == 0xFD:
            return ram[0x71F], ram[0x773], dest, attr
    raise ValueError((task, scroll, ctrl, helper, cpu.pc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    from py65.devices.mpu6502 import MPU

    cpu = MPU()
    cpu.memory[0x8000:] = prg
    # The column routine runs in full. Exactly one of the other three
    # helpers can run per cycle. Replace their bodies with RTS.
    for pc in (RENDER, CORE, ATTR):
        cpu.memory[pc] = 0x60
    counts = Counter()
    print("task scroll control helper next control_out destination attributes")
    for case in product(range(8), range(256), range(256), (0, 6)):
        result = observe(cpu, *case)
        if result != expected(*case):
            raise ValueError((case, result, expected(*case)))
        print(*case, *result[:2], hex(result[2]), int(result[3]))
        counts[hex(result[2]), result[3]] += 1
    cpu.memory[0x92D3:0x92D5] = [RENDER & 255, RENDER >> 8]
    if observe(cpu, 5, 0, 0, 6) == expected(5, 0, 0, 6):
        raise ValueError("missed corrupt dispatch entry")
    print(counts, file=sys.stderr)


if __name__ == "__main__":
    main()
