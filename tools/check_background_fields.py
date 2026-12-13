# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the NTSC background projection from $DC64 to RTS in synthetic RAM.

Vary the same player state across five tile layouts. Check all horizontal
fields before the wall handler, the handler's correction and its final
position in the path. Only ordinary and coin returns are expected. A
different tail, timeout or unmatched return is an error. No movie is used.
The pre_* fields repeat the entry values when no wall runs.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
from random import Random
import sys

from py65.devices.mpu6502 import MPU

from check_impede import (
    ABSOLUTE, ENTRY, FORCE, FRACTION, PAGE, PIXEL, PRG_DIGEST, SPEED, Memory,
)
from check_wall_mask import position
from replay import read_rom


SEED = 0xDC64
LAYOUTS = ("empty", "column", "used", "coin", "column_coin")


def cases(seed):
    rng = Random(seed)
    for x, y, vy, vx, direction in product(
        (469, 471, 474, 477, 483, 487), (118, 124, 126, 144, 158, 165, 172),
        (-4, 0, 2), (-40, -1, 0, 1, 17, 40), (1, 2)
    ):
        extra = (*rng.randbytes(3), rng.choice((1, 2)), rng.randrange(2))
        for layout in LAYOUTS:
            yield layout, x, y, vy, vx, direction, *extra


def fields(m):
    v = (m[SPEED]+128) % 256 - 128
    return position(m), 256*v + m[FORCE], m[0x33], m[ABSOLUTE]


def trial(cpu, layout, x, y, vy, vx, direction, frac, force, saved, face, slot):
    m = cpu.memory
    m[:2048] = bytes(2048)
    if layout in ("column", "used", "column_coin"):
        m[0x64e:0x67f:16] = [0x52]*4
    if layout == "used":
        m[0x66e] = 0x23
    if layout == "coin":
        m[0x64e:0x67f:16] = [0xc2]*4
    if layout == "column_coin":
        m[0x67d], m[0x65e] = 0xc2, 0xc2
    m[0x71a:0x71e] = [1, 2, 85, 84]
    m[0x755], m[14], m[0x754], m[0x74e] = 128, 8, 1, 1
    m[PAGE], m[PIXEL], m[FRACTION] = 1, x-256, frac
    m[SPEED], m[FORCE], m[ABSOLUTE] = vx % 256, force, saved
    m[0xb5], m[0xce], m[0x9f], m[0x1d] = 1, y, vy % 256, 1 if vy < 0 else 2
    m[0x45], m[0x33], m[0x490], m[0x3ee] = direction, face, 255, slot
    cpu.pc, cpu.sp, cpu.x, cpu.y, cpu.a, cpu.p = 0xdc64, 0xfd, 0, 0, 0, cpu.UNUSED
    cpu.stPushWord(0x7fff)
    m.writes.clear()
    start = fields(m)
    before = start
    origin, side, walls, coin, block = "none", 0, 0, 0, 0
    last = None
    wall_start = None
    for _ in range(1500):
        if cpu.pc == 0x8000 and cpu.sp == 0xfd:
            break
        if cpu.pc in (0xde0e, 0xde2e):
            raise ValueError(("unexpected axe or climb", layout, x, y))
        if cpu.pc == 0xde05:
            coin += 1
        if cpu.pc == 0xbced:
            block += 1
        if cpu.pc == ENTRY:
            walls += 1
            wall_start = len(m.writes)
            before = fields(m)
            side = m[0]
            origin = {0xdd41: "foot", 0xddff: "side"}.get(last, "other")
        if last == 0xdf8a and cpu.pc != 0xde02:
            raise ValueError(("unexpected wall continuation", hex(cpu.pc)))
        last = cpu.pc
        cpu.step()
    else:
        raise ValueError(("timeout", layout, x, y, hex(cpu.pc)))

    dx = -256 if side == 1 and vx >= 0 else 256 if side == 2 and vx <= 0 else 0
    expected = start[0]+dx, force if dx else start[1], face, saved
    actual = fields(m)
    horizontal = (SPEED, FORCE, PAGE, PIXEL, FRACTION, 0x33, ABSOLUTE)
    before_writes = sum(addr in horizontal for addr, _ in m.writes[:wall_start])
    ok = (walls <= 1 and origin != "other" and (not walls or side in (1, 2))
          and not (walls and coin) and not before_writes and start == before and actual == expected)
    return origin, walls, side, coin, block, before_writes, *start, *before, *actual, ok


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--seed", type=int, default=SEED)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU(memory=Memory(prg))
    print("seed layout x y vy vx direction frac force saved face slot origin walls side "
          "coin block pre_writes start_x start_v start_face start_saved pre_x pre_v pre_face pre_saved "
          "out_x out_v out_face out_saved match".replace(" ", "\t"))
    counts = Counter()
    controls = set()
    for case in cases(args.seed):
        result = trial(cpu, *case)
        print(args.seed, *case, *result, sep="\t")
        origin, walls, side, coin, block = result[:5]
        counts["cases"] += 1
        counts["failures"] += not result[-1]
        if origin == "none":
            origin = "coin" if coin else "ordinary"
        counts[origin] += 1
        counts["block"] += block
        if walls:
            controls.add((side, result[6] != result[-5]))
        if case[0] == "empty" and (walls or block or coin):
            raise ValueError(("unexpected empty map contact", case))
    print(dict(counts), file=sys.stderr)
    if counts["cases"] != 7560 or counts["failures"]:
        raise SystemExit(1)
    if controls != set(product((1, 2), (False, True))) or not all(
            counts[name] for name in ("ordinary", "foot", "side", "coin", "block")):
        raise ValueError(("missing controls", controls))

    # Redirect the handler's final mask store to the saved speed instead.
    case = ("column", 474, 172, 2, 1, 1, 32, 64, 0, 2, 0)
    good = trial(cpu, *case)
    m = cpu.memory
    if not good[-1] or good[1] != 1 or m[0xdf88:0xdf8a] != [0x90, 4]:
        raise ValueError(("missing mutation baseline", good))
    m[0xdf88:0xdf8a] = [0, 7]
    try:
        bad = trial(cpu, *case)
    finally:
        m[0xdf88:0xdf8a] = [0x90, 4]
    if bad[-1] or bad[:-2] != good[:-2] or bad[-2] == good[-2]:
        raise ValueError(("missed saved speed mutation", good, bad))
    print("saved speed mutation detected", good[-2], bad[-2], file=sys.stderr)


if __name__ == "__main__":
    main()
