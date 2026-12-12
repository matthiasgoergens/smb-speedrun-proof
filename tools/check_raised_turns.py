# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the raised-pipe steering bound on isolated NTSC CPU calls.

Cross every saved magnitude below 25 with ground, jump and fall,
four faces, four commands, four collision masks, B, timer and heat.
Include both branches of the area and engine flags at the selector.
Randomise scratch RAM, incoming registers, flags and speed fractions.
For each fixture check the exact adder, facing before friction and
velocity change. A single mismatch fails the run. Hold movement right
and speed byte 4 to avoid clamping. Pair saved 24 with a deliberately
stale 25 and test a wall-masked Right separately. These fixtures test
the selector and steering calls, not reachability or intervening skids.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import random

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


SEED = 0xB51C


def run_to(cpu, stop):
    for _ in range(64):
        if cpu.pc == stop:
            return
        cpu.step()
    raise ValueError(("missed stop", hex(stop), hex(cpu.pc)))


def check(cpu, rng, saved, state, face, command, mask, b, timer, hot,
          area=3, engine=8, *, speed=4):
    ram = cpu.memory
    ram[:2048] = rng.randbytes(2048)
    cpu.a, cpu.x, cpu.y, flags = rng.randbytes(4)
    cpu.p = (flags | cpu.UNUSED) & ~cpu.DECIMAL
    ram[0x45], ram[0x33], ram[0x700] = 1, face, saved
    ram[0x1d], ram[0x74e], ram[0x0e], ram[0x704] = state, area, engine, 0
    ram[0x0c], ram[0x490], ram[0x0a] = command, mask, b
    ram[0x783], ram[0x703], ram[0x57] = timer, hot, speed
    initial = 256*speed + ram[0x705]
    cpu.pc, cpu.sp = 0xb51c, 0xfd
    cpu.stPushWord(0x7fff)
    run_to(cpu, 0x8000)
    adder = 256*ram[0x701] + ram[0x702]
    running = saved >= 25 if state else area and command == 1 and (b or timer)
    want = (228 if running else 208 if hot else 152) * (1 if face == 1 else 2)
    if (adder, ram[0x33], cpu.sp) != (want, face, 0xfd):
        raise ValueError(("selector", adder, want, ram[0x33], cpu.sp))

    # Ground sets facing before applying the collision mask. Dry air
    # skips friction altogether when there is no horizontal command.
    cpu.pc, stop = (0xb3ac, 0xb3b3) if state else (0xb35d, 0xb366)
    facing = face if state or command == 0 else command
    if not state or command:
        run_to(cpu, 0xb5cc)
        if (ram[0x33], cpu.a) != (facing, command):
            raise ValueError(("pre-friction", ram[0x33], cpu.a, facing, command))
        cpu.step()
        if cpu.a != command & mask:
            raise ValueError(("filter", cpu.a, command, mask))
    run_to(cpu, stop)
    delta = 256*ram[0x57] + ram[0x705] - initial
    if command & mask & 1:
        expected = want
    elif (state and not command) or (not speed and not (command & mask)):
        expected = 0
    else:
        expected = -want
    if (ram[0x33], delta, cpu.sp) != (facing, expected, 0xfd):
        raise ValueError(("steering", ram[0x33], delta, facing, expected, cpu.sp))
    cap = 228 if face == 1 else 456 if facing == 1 else 416
    if saved < 25 and not delta <= adder <= cap:
        raise ValueError(("bound", delta, adder, cap))
    return facing, delta, adder, cap


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rng = random.Random(SEED)
    counts = Counter()
    for case in product(range(25), range(3), range(4), range(4), range(4),
                        (0, 64), (0, 1), (0, 1), (0, 3), (7, 8)):
        try:
            _, delta, adder, cap = check(cpu, rng, *case)
        except ValueError as err:
            raise ValueError(("fixture", case)) from err
        counts[case[1], cap, adder, delta] += 1
    print("seed", SEED, "cases", sum(counts.values()))
    for cap in (228, 416, 456):
        tight = sum(n for (_, c, a, d), n in counts.items() if c == a == d == cap)
        if not tight:
            raise ValueError(("untested limit", cap))
        print("gain", cap, "tight cases", tight)

    # Identical inputs apart from $0700. The airborne turn keeps facing
    # left while Right accelerates, so a stale 25 breaks the 416 bound.
    pair = [check(cpu, random.Random(SEED), saved, 1, 2, 1, 3, 64, 0, 1)
            for saved in (24, 25)]
    blocked = check(cpu, rng, 0, 0, 2, 1, 2, 64, 0, 1, speed=0)
    if pair != [(2, 416, 416, 416), (2, 456, 456, 416)] or blocked != (1, 0, 456, 456):
        raise ValueError(("controls", pair, blocked))
    print("face, gain, adder, cap for saved 24/25", pair, "blocked Right", blocked)


if __name__ == "__main__":
    main()
