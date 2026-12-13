# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the air approach threshold before a prescribed forward wall call."""

import argparse
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_drift_force import call
from check_matched_release import release
from prove_accel import PRG_DIGEST
from replay import read_rom


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    m = cpu.memory
    m[0x8000:] = prg
    best = {}
    print("packed facing command mask saved hot adder raw travel correction")
    for force, facing, command, mask, (saved, hot, base) in product(
            range(256), (1, 2), range(4), range(4), ((2, 0, 152), (2, 1, 208), (25, 0, 228))):
        packed = 512 + force
        fixture = packed, facing, command, mask, saved, hot
        actual = release(cpu, force, command, mask, saved, hot, 1, speed=2, facing=facing)
        adder = base*facing
        raw = packed + (0 if not command else adder if command & mask & 1 else -adder)
        if actual != (adder, raw, facing, 0xfd):
            raise ValueError(("motion", fixture, actual, raw))
        m[0x6d], m[0x86], m[0x400] = 1, 212, 240
        call(cpu, 0xbf09)
        before = 256*m[0x6d] + m[0x86]
        travel = 256*(before-468) + m[0x400] - 240
        m[0] = 2
        call(cpu, 0xdf4b)
        correction = 256*m[0x6d] + m[0x86] - before
        if (travel != 16*(raw//256) or correction != int(raw <= 255)
                or m[0x705] != raw % 256 or (correction and packed > 711)):
            raise ValueError(("wall", fixture, travel, correction, raw))
        if correction:
            best[adder] = max(best.get(adder, 0), packed)
        print(*fixture, adder, raw, travel, correction)
    if best != {304: 559, 416: 671, 456: 711}:
        raise ValueError(("boundary controls", best))
    print(best, file=sys.stderr)


if __name__ == "__main__":
    main()
