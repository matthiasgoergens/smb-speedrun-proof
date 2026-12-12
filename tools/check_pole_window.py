# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare small-player near-side contacts with PlayerBGCollision."""

import argparse
from hashlib import sha256
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_transfer_rom import PRG_DIGEST, begin, RETURN
from replay import read_rom


def prepare(rom):
    prg = read_rom(rom)[16:16 + 32768]
    if sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World PRG")
    cpu = MPU()
    ram = cpu.memory
    ram[0x8000:] = prg
    ram[0x754] = 1  # Small Mario.
    ram[0x74E] = 1  # Overworld.
    ram[0x0E] = 8
    ram[0x1D] = 1
    ram[0x45] = ram[0x33] = 1
    ram[0xB5] = 1
    ram[0x71A:0x71D] = [11, 12, 245]
    # Synthetic block buffer. The shaft is in column six of page twelve.
    for row, tile in enumerate([0x24] + [0x25]*9 + [0x61, 0x54, 0x54]):
        ram[0x506 + 16*row] = tile
    return cpu


def trial(cpu, initial, x, y, speed):
    ram = cpu.memory
    ram[:2048] = initial
    ram[0x6D], ram[0x86] = divmod(x, 256)
    ram[0xCE] = y
    ram[0x9F] = speed
    cpu.a = cpu.x = cpu.y = 0
    begin(cpu, 0xDC64)
    for _ in range(1000):
        cpu.step()
        if cpu.pc == RETURN:
            if cpu.sp != 0xFD or ram[14] not in (4, 8):
                raise ValueError(f"unexpected return at {(x, y, speed)}")
            if ram[14] == 8:
                return -1
            if (ram[0x1D], ram[0x6D], ram[0x86]) != (3, 12, 89):
                raise ValueError(f"unexpected snap at {(x, y, speed)}")
            return ram[0xCE]
    raise ValueError(f"did not return at {(x, y, speed)}")


def check(rom, lines):
    cpu = prepare(rom)
    initial = cpu.memory[:2048]
    count = grabs = immediate = 0
    for x in range(3152, 3168):
        for y in range(144, 192):
            for sign in range(2):
                row = list(map(int, next(lines, "").split()))
                if len(row) != 4 or row[:3] != [x, y, sign]:
                    raise ValueError(f"expected row for {(x, y, sign)}")
                offsets = range(128) if 160 <= y <= 168 else (0, 1, 4, 123, 127)
                for offset in offsets:
                    speed = sign*128 + offset
                    result = trial(cpu, initial, x, y, speed)
                    if result != row[3]:
                        raise ValueError(f"{(x, y, speed)} ROM {result}, Lean {row[3]}")
                    count += 1
                    grabs += result >= 0
                    immediate += result >= 162
    if next(lines, None) is not None:
        raise ValueError("unexpected trailing rows")
    print(f"{count} contacts checked, {grabs} grabs, {immediate} immediate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    check(args.rom, sys.stdin)
