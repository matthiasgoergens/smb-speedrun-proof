# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Cross-check rising player gravity and the coin exit without a movie."""

import argparse
import csv
import hashlib
from pathlib import Path
from random import Random
import sys

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


def prepare(cpu, ram, pc):
    cpu.memory[:2048] = ram
    cpu.pc, cpu.sp, cpu.x = pc, 0xFD, 0
    cpu.a, cpu.y, cpu.p = ram[10], ram[11], ram[12] & ~cpu.DECIMAL
    cpu.stPushWord(0x7FFF)


def flight(cpu, ram, height, held, released, hold, count, rows):
    prepare(cpu, ram, 0xBF59)
    m = cpu.memory
    m[0xCE], m[0x416] = height, 0
    m[0x9F], m[0x433] = 252, 0
    pos, speed = 256 * height, -1024
    for age in range(1, count + 1):
        g = held if age <= hold else released
        m[0x709] = g
        if age > 1:
            cpu.pc = 0xBF59
            cpu.stPushWord(0x7FFF)
        for _ in range(50):
            cpu.step()
            if cpu.pc == 0x8000 and cpu.sp == 0xFD:
                break
        else:
            raise ValueError(("gravity return", cpu.pc, cpu.sp))
        pos, speed = pos + speed, speed + g
        y = 256 * m[0xCE] + m[0x416]
        v = 256 * ((m[0x9F] + 128) % 256 - 128) + m[0x433]
        rows.writerow(("gravity", height, held, hold, age, y, v, pos, speed, "", "", ""))
        if (y, v) != (pos, speed) or v >= 0:
            raise ValueError(("gravity", height, held, hold, age, y, v, pos, speed))
        if age >= 2 and not 72 <= y // 256 <= 168:
            raise ValueError(("height", y))
        if y // 256 == 168 and (height, age) not in ((172, 1), (176, 2)):
            raise ValueError(("unexpected coin row", height, age))


def foot(cpu, ram, pixel, tile):
    prepare(cpu, ram, 0xDCF6)
    m = cpu.memory
    m[0x6D], m[0x86] = divmod(pixel, 256)
    m[0xCE], m[0xEB], m[0x67D] = 168, 14, tile
    for _ in range(160):
        cpu.step()
        if cpu.pc in (0xDD07, 0xDE05):
            return hex(cpu.pc)
    raise ValueError(("foot exit", pixel, tile, cpu.pc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rng = Random(0xBF59)
    rows = csv.writer(sys.stdout)
    rows.writerow(("test", "origin", "held_gravity", "hold", "age", "y", "v",
                   "expected_y", "expected_v", "pixel", "coin_exit", "empty_exit"))
    for height in range(116, 177):
        ram = rng.randbytes(2048)
        for held, released, count in ((32, 112, 9), (30, 96, 11)):
            for hold in range(1, count + 1):
                flight(cpu, ram, height, held, released, hold, count, rows)
    for pixel in range(462, 474):
        ram = rng.randbytes(2048)
        coin = foot(cpu, ram, pixel, 0xC2)
        empty = foot(cpu, ram, pixel, 0)
        rows.writerow(("foot", *("",) * 8, pixel, coin, empty))
        if (coin, empty) != ("0xde05", "0xdd07"):
            raise ValueError(("coin", pixel, coin, empty))


if __name__ == "__main__":
    main()
