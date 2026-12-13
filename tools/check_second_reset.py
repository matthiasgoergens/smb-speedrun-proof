# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise two NTSC horizontal moves and a right-wall correction.

Supply speed bytes directly, leaving acceleration and contact reachability
to the caller. Give the first move its optimistic +32 subpixels. Cross all
position fractions with page boundaries, a 4-2 interior point, four force
bytes and second speeds 0..4. Speed 5 should break the -160 ceiling.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_impede import COLLISION, ENTRY, FORCE, FRACTION, PAGE, PIXEL, PRG_DIGEST, SPEED, TIMER
from check_player_move import call
from check_raised_turns import run_to
from replay import read_rom


def position(ram):
    return (ram[PAGE] << 16) + (ram[PIXEL] << 8) + ram[FRACTION]


def observe(cpu, pixel, fraction, force, speed):
    ram = cpu.memory
    ram[:2048] = bytes(2048)
    ram[FORCE], ram[COLLISION] = force, 255
    start = 256*pixel + fraction
    page, low, frac, _ = call(cpu, 0xBF09, *divmod(pixel, 256), fraction, 2, 0)
    first = position(ram) - start
    call(cpu, 0xBF09, page, low, frac, speed, 0)
    second = position(ram) - start
    ram[0] = 1
    cpu.pc = ENTRY
    cpu.stPushWord(0x7FFF)
    run_to(cpu, 0x8000)
    return (first, second, position(ram) - start, ram[SPEED], ram[FORCE],
            ram[TIMER], ram[COLLISION], cpu.sp)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = [0]*6
    for case in product((255, 256, 479, 511, 512), range(256), (0, 1, 127, 255), range(6)):
        pixel, fraction, force, speed = case
        observed = observe(cpu, *case)
        moved = 32 + 16*speed
        expected = (32, moved, moved-256, 0, force, 16, 254, 0xFD)
        if observed != expected or (observed[2] <= -160) != (speed <= 4):
            raise ValueError((case, observed, expected))
        print(*case, *observed)
        counts[speed] += 1
    print(f"{sum(counts[:5])} resets at or below -160, {counts[5]} controls at -144",
          file=sys.stderr)


if __name__ == "__main__":
    main()
