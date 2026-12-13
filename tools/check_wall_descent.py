# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the contact assumptions in WallDescent on a QuickNES wall map.

Each initial case resets RAM at background entry. Pickup follow-ups keep
the preceding call’s map and reset the CPU registers. The horizontal
speed, height and fall speed are prescribed, so this checks the projection
locally without asserting that the controller can reach every input.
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


def observe(cpu, ram, preserve_coin, x, y, speed, vy, *, direction=1, mode=None, trace=None):
    m = cpu.memory
    m[:2048] = ram
    if not preserve_coin:
        m[0x67d] = 0
    m[0x86], m[0xce], m[0x57], m[0x9f] = x-256, y, speed, vy % 256
    m[0x45], m[0x785] = direction, 0
    m[0x1d] = mode if mode is not None else (1 if vy < 0 else 2)
    cpu.pc, cpu.sp, cpu.x, cpu.p = 0xdc64, 0xfd, 0, cpu.UNUSED
    cpu.stPushWord(0x7fff)
    origin = "none"
    for _ in range(1500):
        if trace is not None:
            if cpu.pc in (0xdc86, 0xdcf6, 0xdd0a):
                trace[cpu.pc] = m[0x1d]
            elif cpu.pc == 0xb920:
                trace[cpu.pc] = cpu.x
        if cpu.pc == 0xdd41:
            origin = "foot"
        if cpu.pc == 0xddff:
            origin = "side"
        if cpu.pc == 0x8000 and cpu.sp == 0xfd:
            return origin, 256*m[0x6d]+m[0x86], m[0xce], m[0x57], m[0x1d]
        cpu.step()
    raise ValueError(("background timeout", hex(cpu.pc), x, y, speed, vy))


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
    failures = []
    pickups = []
    print("coin x y speed vy origin exit_x exit_y exit_speed mode test result")
    for coin, x, y, speed in product((0, 1), range(474, 488), range(117, 181), (1, 11, 40)):
        jumps = (-4,) if y == 124 else (-5,) if y == 123 else ()
        for vy in (0, 1, 4, *jumps):
            case = coin, x, y, speed, vy
            result = observe(cpu, ram, *case)
            origin, _, height, velocity, mode = result
            if vy < 0:
                test = "relaunch" if x < 478 else "outside"
                ok = origin == "side" and velocity == 0
            elif y % 16 >= 5:
                test = "feet"
                ok = origin == "foot" and velocity == 0
            else:
                test = "top" if y < 133 and x < 478 else "snap"
                ok = height == y // 16 * 16 and mode == 0
                if test == "top":
                    ok = ok and origin == "side" and velocity == 0
            print(*case, *result, test, int(ok))
            counts[coin, test, ok] += 1
            if test == "outside":
                if velocity != speed:
                    failures.append((case, result))
            elif coin and x < 477 and 160 <= y <= 175:
                if ok or velocity != speed or cpu.memory[0x67d] or mode == 0:
                    failures.append((case, result))
                pickups.append((case, bytes(cpu.memory[:2048])))
            elif not ok:
                failures.append((case, result))
    if len(pickups) != 432:
        raise ValueError(("pickup count", len(pickups)))
    print("pickup_index dx dy origin exit_x exit_y exit_speed mode result")
    for index, (case, after) in enumerate(pickups):
        _, x, y, speed, vy = case
        for dx, dy in product(range(2), range(6)):
            # Preserve the map returned by the pickup. The movement between
            # the calls is supplied directly, including fractional carries.
            result = observe(cpu, after, True, x+dx, y+dy, speed, vy)
            origin, _, _, velocity, _ = result
            expected = "side" if (y+dy) % 16 < 5 else "foot"
            ok = velocity == 0 and origin == expected
            print(index, dx, dy, *result, int(ok))
            counts["follow", expected, ok] += 1
            if not ok:
                failures.append((case, dx, dy, result))
    print(dict(counts), file=sys.stderr)
    if failures:
        raise ValueError((len(failures), failures[:3]))
    if not counts[0, "outside", False]:
        raise ValueError("missing out-of-range control")


if __name__ == "__main__":
    main()
