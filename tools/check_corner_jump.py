# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Link four background calls on a fast jump from Y=144 with A held once.

Prescribe the speed byte and direction independently on every move and
carry the corrected position and map between calls. Each output row is a
prefix. Stop on a head hit or on leaving the post-crossing region. Speed
sequences here need not be attainable by controllers.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_wall_descent import observe, snapshot
from prove_accel import PRG_DIGEST
from replay import read_rom


RISE = ((139, -5), (134, -5), (129, -4), (126, -4))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC PRG")
    ram = snapshot(args.core, rom, args.maru)
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    print("coin phase path raw y vy origin exit_x exit_y exit_speed mode exit_vy stop test")

    def visit(state, pos, prefix, k):
        y, vy = RISE[k]
        for speed, direction in product((-1, 0, 1, 2), (1, 2)):
            path = f"{prefix}/{speed},{direction}"
            raw = pos + 16*speed
            m = bytearray(state)
            m[0x400] = raw % 256
            result = observe(cpu, m, True, raw // 256, y, speed % 256, vy, direction=direction)
            origin, x, height, velocity, mode = result
            vertical = cpu.memory[0x9f]
            stop = x*256 + cpu.memory[0x400]
            if raw >= 472*256:
                # The second move can reach the brick from phase 240
                # with speed bytes -1, +2. It ends the rise below the top.
                resumed = vertical < 128 and mode != 0 and height == y >= 133
                test = "brick" if resumed else "unexpected"
            elif (origin != "side" or vertical < 128 or height != y or mode == 0
                  or stop > pos-16 or stop > raw or velocity not in (0, 255)):
                test = "unexpected"
            elif stop < 469*256:
                test = "recross"
            else:
                test = "rise"
            counts[k+1, test] += 1
            print(coin, phase, path, raw, y, vy, *result, vertical, stop, test)
            if test == "rise" and k+1 < len(RISE):
                visit(bytes(cpu.memory[:2048]), stop, path, k+1)

    for coin, phase in product((0, 1), range(0, 256, 16)):
        m = bytearray(ram)
        if not coin:
            m[0x67d] = 0
        visit(m, 471*256 + phase, "", 0)
    # Place the fourth call just outside the linked bound. The foot
    # correction must now be visible to the harness.
    m = bytearray(ram)
    m[0x400] = 0
    result = observe(cpu, m, True, 472, 126, 255, -4, direction=2)
    vertical = cpu.memory[0x9f]
    print(1, 0, "isolated", 472*256, 126, -4, *result, vertical,
          result[1]*256 + cpu.memory[0x400], "control")
    print(dict(counts), file=sys.stderr)
    if result != ("foot", 473, 126, 0, 1) or vertical != 0:
        raise ValueError(("missing forward correction", result, vertical))
    if any(test == "unexpected" for _, test in counts) or not all(
            counts[key] for key in ((1, "brick"), (2, "brick"), (4, "rise"), (4, "recross"))):
        raise ValueError("unexpected linked corner result")


if __name__ == "__main__":
    main()
