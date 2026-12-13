# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check fractional fast jumps against the NTSC player gravity routine.

Start with synthetic RAM. Select gravity externally and preserve the
returned state through both neighbours of any skip. No collisions or input
processing are simulated, so this does not establish reachability.
"""

import argparse
import hashlib
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_raised_turns import run_to
from prove_accel import PRG_DIGEST
from replay import read_rom


def flight(cpu, origin, hold, frac):
    m = cpu.memory
    m[:2048] = bytes(2048)
    y, v = 256*origin + frac, -1280
    m[0xb5], m[0xce], m[0x416], m[0x9f] = 1, origin, frac, 251
    heights = []
    check_after = None
    for tick in range(60):
        rate = 40 if tick < hold else 144
        m[0x709] = rate
        cpu.pc, cpu.sp, cpu.x, cpu.p = 0xbf4d, 0xfd, 0, cpu.UNUSED
        cpu.stPushWord(0x7fff)
        run_to(cpu, 0x8000)
        z = 65536*(m[0xb5]-1) + 256*m[0xce] + m[0x416]
        w = 256*((m[0x9f]+128) % 256-128) + m[0x433]
        expected = v + rate
        if expected >= 1024 and expected % 256 >= 128:
            expected = 1024
        case = origin, hold, frac, tick
        if (z, w, cpu.sp) != (y+v, expected, 0xfd):
            raise ValueError((case, z, w, y+v, expected, cpu.sp))
        pixels = z//256 - y//256
        skip = z//4096 > y//4096 and z % 4096 >= 1280
        print(*case, y, v, rate, z, w, pixels, int(skip))
        if skip != (y % 4096 + v >= 5376) or pixels > 6:
            raise ValueError(("crossing", case, y, z))
        heights.append(y)
        if skip:
            if tick < 3 or check_after is not None or v != 1288:
                raise ValueError(("unexpected skip", case))
            if not 1088 <= heights[tick-3] % 4096 <= 1095:
                raise ValueError(("earlier window", case))
            check_after = tick + 4
        if tick == check_after:
            if not 256 <= y % 4096 <= 263:
                raise ValueError(("later window", case))
            check_after = None
        yield case, pixels, skip
        if tick >= hold and v == 1024 and check_after is None:
            return
        y, v = z, w
    raise ValueError(("no terminal step", origin, hold, frac))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    print("origin hold fraction tick y speed rate next_y next_speed pixels skip")
    for origin in (176, 175, 167):
        six, skips = set(), set()
        calls = 0
        for hold in (range(1, 33) if origin == 176 else (3, 21)):
            for frac in range(256):
                for case, pixels, skip in flight(cpu, origin, hold, frac):
                    calls += 1
                    if pixels == 6:
                        six.add(case)
                    if skip:
                        skips.add(case)
        short = {(origin, 3, f, 20) for f in range(8, 16)}
        long = {(origin, 21, f, 33) for f in range(168, 176)}
        expected = {176: set(), 175: short, 167: long}[origin]
        if six != short | long or skips != expected:
            raise ValueError(("phase mismatch", six ^ (short | long), skips ^ expected))
        print(origin, "calls", calls, "six", len(six), "skips", len(skips), file=sys.stderr)


if __name__ == "__main__":
    main()
