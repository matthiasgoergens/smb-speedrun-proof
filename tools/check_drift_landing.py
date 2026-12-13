# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise 4-2 foot and landing branches on the NTSC frame 6783 map."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_coast_side import snapshot
from prove_accel import PRG_DIGEST
from replay import read_rom


def observe(cpu, ram, pixel, y, left, right, down, *, speed=3*256+89):
    m = cpu.memory
    m[:2048] = ram
    cell = 0x64d + 16*((y-112)//16)
    m[cell], m[cell+1] = left, right
    m[0x86], m[0xce], m[0xeb] = pixel-256, y, 14
    m[0x9f], m[0x433] = divmod(speed, 256)
    m[0x70e], m[0x0b], m[0x45] = 0, down, 2
    cpu.pc, cpu.sp, cpu.x, cpu.p = 0xdcf6, 0xfd, 0, cpu.UNUSED
    feet = []
    for _ in range(500):
        if cpu.pc in (0xdd04, 0xdd0a):
            feet.append(cpu.a)
        if cpu.pc in (0xdd5e, 0xdf4b) and cpu.sp == 0xfd:
            return (*feet, hex(cpu.pc), m[0x9f], m[0x433])
        cpu.step()
    raise ValueError(("foot path", hex(cpu.pc), cpu.sp))


def cases():
    for x, row, dy, tile, down in product(range(468, 484), (128, 144, 160),
                                         range(5), (0x52, 0x23), (0, 4)):
        yield "land", (x, row+dy, 0, tile, down), (
            tile if x >= 477 else 0, tile, "0xdd5e", 0, 0)
    for row, dy in product((112, 128, 144, 160), range(5, 16)):
        for x in range(461, 468):
            yield "clear", (x, row+dy, 0, 0x52, 0), (0, 0, "0xdd5e", 3, 89)
        yield "edge", (468, row+dy, 0, 0x52, 0), (0, 0x52, "0xdf4b", 3, 89)
        yield "solid", (467, row+dy, 0x52, 0x52, 0), (0x52, 0x52, "0xdf4b", 3, 89)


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
    cpu.memory[0x8000:] = prg
    counts = Counter()
    print("case x y left_cell right_cell down left_foot right_foot pc speed fraction")
    for name, inputs, expected in cases():
        result = observe(cpu, ram, *inputs)
        print(name, *inputs, *result)
        if result != expected:
            raise ValueError((name, inputs, result, expected))
        counts[name] += 1
    print(dict(counts), file=sys.stderr)


if __name__ == "__main__":
    main()
