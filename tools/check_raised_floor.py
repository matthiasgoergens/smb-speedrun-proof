# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the NTSC 8-4 foot probes from $DCF6 up to $DD5E.

Test each vertical speed byte, both movement states and both Down
settings across five X positions and the five snap heights on each
floor. Pair selected boundary speeds with absent-pipe and filled-
neighbour controls, keeping the same randomised RAM and registers.
These are CPU fixtures, not claims about reachable game states.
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


SEED = 0xdcf6


def trial(cpu, initial, registers, case, variant):
    i, floor, h, vy, state, down = case
    x = 2419+i
    ram = cpu.memory
    ram[:2048] = initial
    ram[0x6d], ram[0x86] = divmod(x, 256)
    ram[0xce], ram[0x9f], ram[0x1d] = floor+h, vy, state
    ram[0xeb], ram[0x70e], ram[0x0e] = 14, 0, 8
    ram[0x0b] = 4 if down else 0
    neighbour = 98 if variant == "filled" else 0
    ram[0x637] = ram[0x647] = neighbour
    ram[0x638], ram[0x648] = (0, 0) if variant == "absent" else (20, 98)
    cpu.pc, cpu.sp = 0xdcf6, 0xfd
    cpu.a, cpu.x, cpu.y, flags = registers
    cpu.p = (flags | cpu.UNUSED) & ~cpu.DECIMAL

    # Small player feet at X+3 and X+12. Only the right foot can
    # reach column 152. A non-empty left cell has priority.
    left = neighbour
    right = neighbour if i == 0 else ram[0x638 if floor == 96 else 0x648]
    tile = left or right
    hit = tile != 0 and vy < 128
    expected = ram[:2048]
    if hit:
        expected[0xce] = floor
        for addr in (0x9f, 0x433, 0x484, 0x1d):
            expected[addr] = 0

    probes = []
    groups = []
    snapped = False
    for _ in range(256):
        if cpu.pc == 0xdd5e:
            break
        if cpu.pc in (0xdd01, 0xdd0a):
            probes.append((cpu.y, cpu.a))
        elif cpu.pc == 0xdf9d:  # return from $DFB0
            groups.append((cpu.a, cpu.x))
        elif cpu.pc == 0xdd4b:
            snapped = True
        cpu.step()
    else:
        raise ValueError(("floor dispatch", case, variant, hex(cpu.pc)))

    if probes != [(15, left), (16, right)] or (ram[0], ram[1]) != (right, left):
        raise ValueError(("feet", case, variant, probes, ram[:2]))
    if (groups != ([(tile, tile >> 6)] if tile else []) or cpu.x != tile >> 6
            or cpu.sp != 0xfd or snapped != hit):
        raise ValueError(("landing", case, variant, groups, cpu.x, cpu.sp, snapped))
    # Only the zero-page workspace and call stack may be clobbered.
    # In particular X, its fraction, speed, facing and $0490 survive.
    if ram[8:256] != expected[8:256] or ram[512:2048] != expected[512:2048]:
        changed = [(hex(a), expected[a], ram[a]) for a in range(8, 2048)
                   if not 256 <= a < 512 and ram[a] != expected[a]]
        raise ValueError(("unexpected writes", case, variant, changed))
    return "snap" if hit else "rising" if tile else "empty", tuple(groups)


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
    for case in product(range(5), (96, 112), range(5), range(256), (1, 2), (False, True)):
        initial = rng.randbytes(2048)
        registers = rng.randbytes(4)
        variants = ("pipe", "absent", "filled") if case[3] in (0, 127, 128, 255) else ("pipe",)
        for variant in variants:
            outcome, groups = trial(cpu, initial, registers, case, variant)
            counts[variant, outcome, groups] += 1
    print("seed", SEED, "cases", sum(counts.values()))
    for key, count in sorted(counts.items()):
        print(*key, count)


if __name__ == "__main__":
    main()
