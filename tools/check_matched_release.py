# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check isolated selector and air calls with a zero speed byte.

Pair facing Left and movement Left with the same facing and movement
Right. Hold air state and dry land fixed. Exercise every force, raw
direction and mask at each of the three land adders. Emit every case.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_raised_turns import run_to
from prove_accel import PRG_DIGEST
from replay import read_rom


def release(cpu, force, command, mask, saved, hot, moving, *, air=True, speed=0, facing=2):
    ram = cpu.memory
    ram[:2048] = bytes(2048)
    cpu.a = cpu.x = cpu.y = 0
    cpu.p = cpu.UNUSED
    ram[0x1d], ram[0x74e], ram[14] = int(air), 3, 8
    ram[0x33], ram[0x45] = facing, moving
    ram[0x57] = speed
    ram[0x705], ram[0x700], ram[0x703] = force, saved, hot
    ram[12], ram[0x490] = command, mask
    cpu.pc, cpu.sp = 0xb51c, 0xfd
    cpu.stPushWord(0x7fff)
    run_to(cpu, 0x8000)
    adder = 256*ram[0x701] + ram[0x702]
    cpu.pc, stop = (0xb3ac, 0xb3b3) if air else (0xb35d, 0xb366)
    run_to(cpu, stop)
    speed = 256*((ram[0x57]+128) % 256-128)+ram[0x705]
    return adder, speed, ram[0x33], cpu.sp


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    peaks = {}
    for force, command, mask, (saved, hot, base) in product(
            range(256), range(4), range(4), ((0, 0, 152), (24, 1, 208), (25, 0, 228))):
        for moving in (2, 1):
            fixture = force, command, mask, saved, hot, moving
            observed = release(cpu, *fixture)
            adder = base if moving == 2 else 2*base
            filtered = command & mask
            gain = adder if filtered & 1 else -adder if filtered else 0
            expected = adder, force+gain, 2, 0xfd
            if observed != expected:
                raise ValueError((fixture, observed, expected))
            print(*fixture, *observed)
            peaks[moving] = max(peaks.get(moving, 0), observed[1])
    if peaks != {2: 483, 1: 711}:
        raise ValueError(("missing extrema", peaks))
    # Isolate the 199→213 schedule row's 696 threshold. Keep the
    # direction mismatch and unmasked Right fixed across the boundary.
    for saved, hot, force in product(range(256), (0, 1), (239, 240)):
        fixture = force, 1, 3, saved, hot, 1
        observed = release(cpu, *fixture)
        print("cutoff", *fixture, *observed)
        if (observed[1] >= 696) != (saved >= 25 and force >= 240):
            raise ValueError(("release threshold", fixture, observed))
    # Observe $0700 before collision, including raw nonzero commands
    # which the mask reduces to neutral at friction entry.
    for air, command, mask in product((False, True), range(4), range(4)):
        observed = release(cpu, 240, command, mask, 25, 1, 1, air=air)
        saved = cpu.memory[0x700]
        print("stale", int(air), command, mask, saved, *observed)
        expected = 25 if air and command == 0 else abs(observed[1] // 256)
        if saved != expected:
            raise ValueError(("saved magnitude", air, command, mask, saved, observed))
    print("matched", peaks[2], "mismatched", peaks[1], file=sys.stderr)


if __name__ == "__main__":
    main()
