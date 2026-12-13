# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check first-wall foot probes and corrections in the NTSC 4-2 map.

Start at $DCF6 after the head probe. Sweep artificial states against the
QuickNES map used in check_coast_height, with and without the coin. Stop
before side probes, landing or coin collection to isolate the foot decision.
"""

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


SKIP, LAND, COIN, WALL = 0xDD5E, 0xDD44, 0xDE05, 0xDF4B


def observe(cpu, ram, x, y, direction, vy, speed, coin):
    m = cpu.memory
    m[:2048] = ram
    m[0x86], m[0xce], m[0x45], m[0x9f] = x-256, y, direction, vy % 256
    m[0x57], m[0xeb], m[0x67d] = speed % 256, 14, coin
    m[0x785], m[0x490] = 0, 255
    cpu.pc, cpu.sp, cpu.x, cpu.p = 0xdcf6, 0xfd, 0, cpu.UNUSED
    cpu.stPushWord(0x7fff)
    side = 0
    for _ in range(400):
        if cpu.pc in (SKIP, LAND, COIN, 0x8000):
            if cpu.sp != (0xfd if cpu.pc == 0x8000 else 0xfb):
                raise ValueError(("stack", cpu.pc, cpu.sp))
            return (WALL if cpu.pc == 0x8000 else cpu.pc, side,
                    256*m[0x6d]+m[0x86]-x, m[0x57], m[0x785], m[0x490])
        if cpu.pc == WALL:
            side = m[0]
        cpu.step()
    raise ValueError(("foot probe", hex(cpu.pc), cpu.sp))


def expected(x, y, direction, vy, speed, coin):
    if coin and 160 <= y < 176 and x < 477:
        target = COIN
    elif vy < 0 or (x < 468 and y < 176):
        target = SKIP
    elif y % 16 < 5:
        target = LAND
    else:
        dx = -1 if direction == 1 and speed >= 0 else int(direction == 2 and speed <= 0)
        return WALL, direction, dx, 0 if dx else speed % 256, 16 if dx else 0, 255-direction
    return target, 0, 0, speed % 256, 0, 255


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
    tiles = [ram[row:row+3].hex() for row in range(0x64d, 0x68e, 16)]
    if tiles != ["005252"]*3 + ["c25252", "545454"] or ram[0x70e]:
        raise ValueError(("map or spring", tiles, ram[0x70e]))

    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    for case in product(range(467, 509), range(116, 177), (1, 2), (-1, 0), (-1, 0, 1), (0, 194)):
        result = observe(cpu, ram, *case)
        print(*case, *result)
        if result != expected(*case):
            raise ValueError((case, result, expected(*case)))
        counts[hex(result[0])] += 1
    print(sum(counts.values()), dict(counts), file=sys.stderr)


if __name__ == "__main__":
    main()
