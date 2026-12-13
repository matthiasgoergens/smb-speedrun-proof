# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Test net progress after an NTSC wall correction in 1/256 pixel units.

Run only $DF4B through RTS. The position at entry is synthetic and the
start of the tick is reconstructed assuming ordinary horizontal integration
with no other position or speed changes. No reachability claim is made.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_impede import (
    ABSOLUTE, COLLISION, FORCE, PRG_DIGEST, SPEED, TIMER, Case, Memory, observe,
)
from check_wall_mask import position
from replay import read_rom


def cases():
    # Pixel 477 is near the proposed release. The other two straddle a page.
    return product((1, 2), range(-40, 41), (0, 255), (477, 511, 512),
                   (0, 255), (1, 2), (0, 255), (15, 16))


def check(cpu, side, speed, force, pixel, frac, face, saved, timer):
    entry = 256*pixel + frac
    start = entry - 16*speed
    case = Case(side, speed % 256, *divmod(pixel, 256), fraction=frac,
                force=force, absolute=saved, timer=timer)
    m = cpu.memory
    m[0x33] = face
    _, writes, *_ = observe(cpu, case)
    # A speed of zero or an existing timer of 16 can hide an actual store.
    refresh = (TIMER, 16) in writes
    clear = (SPEED, 0) in writes
    net = position(m) - start
    actual = (position(m), m[SPEED], m[FORCE], m[0x33], m[ABSOLUTE], m[TIMER],
              m[COLLISION], refresh, clear)
    reset = speed >= 0 if side == 1 else speed <= 0
    correction = (-256 if side == 1 else 256) if reset else 0
    expected = (entry + correction, 0 if reset else speed % 256, force, face,
                saved, 16 if reset else timer, 255 ^ side, reset, reset)
    return (start, entry, *actual, net, actual == expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU(memory=Memory(prg))
    print("side speed force pixel fraction face saved timer start entry end speed_byte "
          "out_force out_face out_saved out_timer mask refreshed cleared net match".replace(" ", "\t"))
    counts = Counter()
    controls = set()
    for case in cases():
        result = check(cpu, *case)
        print(*case, *result, sep="\t")
        side, speed = case[:2]
        refresh, clear, net, match = result[-4:]
        counts["cases"] += 1
        counts["failures"] += not match
        if refresh and clear:
            counts[f"side_{side}_resets"] += 1
            counts[f"side_{side}_advances"] += net > 0
            if side == 1 and speed in (15, 16, 17):
                controls.add((speed, net))
    print(dict(counts), file=sys.stderr)
    if counts["cases"] != 15552 or counts["failures"]:
        raise SystemExit(1)
    if controls != {(15, -16), (16, 0), (17, 16)}:
        raise ValueError(("unexpected right-wall threshold", controls))


if __name__ == "__main__":
    main()
