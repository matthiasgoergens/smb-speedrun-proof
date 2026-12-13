# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Sweep the first collision after a possible 4-2 relaunch.

Start at $DC64 on the Maru frame 6783 map. Supply the post-movement
coordinates and speed bytes directly. A displacement of +1 is a one-pixel
correction alone. Reachability and the incoming horizontal movement are
outside this check.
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


def observe(cpu, ram, pixel, base, jump, speed, tile, timer):
    m = cpu.memory
    m[:2048] = ram
    m[0x67d], m[0x784] = 0, timer
    # Only change an existing brick above the landing. The top has air.
    if base > 128:
        m[0x64e + base - 144] = tile
    m[0x86], m[0xce], m[0x45] = pixel - 256, base - jump, 2
    m[0x57], m[0x9f], m[0x1d] = speed % 256, -jump % 256, int(jump != 0)
    m[0x785] = 0
    cpu.pc, cpu.sp, cpu.x, cpu.p = 0xdc64, 0xfd, 0, cpu.UNUSED
    cpu.stPushWord(0x7fff)
    head, side, origin = None, None, None
    for _ in range(1500):
        if cpu.pc == 0xdcc4:
            head = cpu.a
        elif cpu.pc == 0xdd41:
            origin = "foot"
        elif cpu.pc == 0xddff:
            origin = "side"
        elif cpu.pc == 0xdf4b:
            side = m[0]
        elif cpu.pc == 0x8000 and cpu.sp == 0xfd:
            return (head, origin, side, 256*m[0x6d]+m[0x86]-pixel,
                    m[0xce], m[0x9f], m[0x57], m[0x1d], m[0x785], m[0x490])
        cpu.step()
    raise ValueError(("background", hex(cpu.pc), cpu.sp))


def expected(pixel, base, jump, speed, tile, timer):
    y = base - jump
    if jump and pixel >= 472 and base > 128:
        vy = int(tile == 0x23 or timer != 0)
        return tile, "foot", 2, 1, y, vy, 0, 1, 16, 253
    head = 0x52 if not jump and pixel >= 472 else 0
    dx = -1 if speed == 0 else 0
    return (head, "side", 1, dx, y, -jump % 256, speed % 256,
            int(jump != 0), 16 if dx else 0, 254)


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
    if (ram[0x63e:0x67f:16] != bytes([0, 82, 82, 82, 82])
            or ram[0x754] != 1 or ram[0x70e] or ram[0x3ee]):
        raise ValueError("unexpected head tiles, player size, spring or block slot")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    for base in (128, 144, 160):
        tiles = (0,) if base == 128 else (0x52, 0x23)
        for case in product(range(468, 478), (base,), (0, 4, 5), range(-40, 1), tiles, (0, 1)):
            observed = observe(cpu, ram, *case)
            print(*case, *observed)
            if observed != expected(*case):
                raise ValueError((case, observed, expected(*case)))
            counts[base, observed[3]] += 1
    print(sum(counts.values()), dict(counts), file=sys.stderr)


if __name__ == "__main__":
    main()
