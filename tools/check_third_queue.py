# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Test 8-4 queue writes outside movie play on the World NTSC PRG.

Pair both dry commands with every match mask and occupancy mask.
Exercise every object timer and all three object slots. A stale busy
record and a page-16 rewind are controls for repeated launches.
Fail at the first differing queue, timer, cursor or slot effect.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_loop import reach
from prove_accel import PRG_DIGEST
from replay import read_rom


def decode(cpu, offset, slot, timer):
    ram = cpu.memory
    cpu.pc, cpu.sp, cpu.x, cpu.y = 0x9595, 0xfd, slot, offset
    ram[8], ram[0xe7], ram[0xe8] = slot, 0xfc, 0xa3
    page, col = (13, 13) if offset == 74 else (14, 10)
    ram[0x725], ram[0x726], ram[0x72a] = page, col, page
    ram[0x72c] = offset if timer >= 128 else offset+2
    ram[0x72d+slot] = offset if timer < 128 else 0
    ram[0x730+slot] = timer
    reach(cpu, {0x973f})
    state = (ram[0x72c], ram[0x72d+slot], ram[0x730+slot])
    if state != (offset+2, offset, timer):
        raise ValueError(("cursor", offset, slot, timer, state))
    return ram[0x6cd]


def consume(cpu, slot, expected):
    ram = cpu.memory
    cpu.pc, cpu.sp, cpu.x = 0xc12f, 0xfd, slot
    reach(cpu, {0xc141})
    if (ram[0x6cd], ram[15+slot], ram[22+slot]) != (0, 1, expected):
        raise ValueError(("dispatch", slot, expected))


def sweep(cpu):
    ram = cpu.memory
    count = 0
    for off, matches, live in product((74, 82), range(64), range(64)):
        ram[:2048] = [0]*2048
        cmd = 20 if off == 74 else 24
        ram[15:21] = [(live >> i) & 1 for i in range(6)]
        ram[22:28] = [cmd if matches & (1 << i) else 13 for i in range(6)]
        ram[0x6cd] = 24 if off == 74 else 20
        slot = (matches+live) % 3
        value = decode(cpu, off, slot, 255)
        if value != (0 if matches & 31 else cmd):
            raise ValueError(("match", off, matches, live, value))
        print("mask", off, matches, live, slot, value)
        count += 1
    print("masks", count)
    count = 0
    for off, slot, timer in product((74, 82), range(3), range(256)):
        ram[:2048] = [0]*2048
        cmd = 20 if off == 74 else 24
        value = decode(cpu, off, slot, timer)
        if value != cmd:
            raise ValueError(("write", off, slot, timer, value))
        index = timer % 6
        consume(cpu, index, cmd)
        print("timer", off, slot, timer, value, index)
        count += 1
    print("timers", count)


def controls(cpu):
    ram = cpu.memory
    for first, reset in product((4, 5), (False, True)):
        ram[:2048] = [0]*2048
        if decode(cpu, 74, 0, 255) != 20:
            raise ValueError("missing launch")
        consume(cpu, first, 20)
        if reset:
            cpu.pc, cpu.sp, cpu.y = 0xc08c, 0xfd, 10
            reach(cpu, {0xc0cb})
            if ram[0x72c] != 64:
                raise ValueError("unexpected reset cursor")
            cpu.pc = 0xd071
            reach(cpu, {0xd07e})
            if ram[0x13] or ram[0x14] != int(first == 5):
                raise ValueError("unexpected survivors")
        # Either a second traversal, or deliberately corrupt the
        # idle timer to force the decoder to reuse the saved index.
        again = decode(cpu, 74, 0, 255 if reset else 0)
        if again != (20 if reset or first == 5 else 0):
            raise ValueError(("second launch", first, reset, again))
        if again:
            consume(cpu, 9-first, 20)
        print("control", first, reset, again, ram[0x13], ram[0x14])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    sweep(cpu)
    controls(cpu)


if __name__ == "__main__":
    main()
