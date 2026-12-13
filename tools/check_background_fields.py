# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the NTSC background projection from $DC64 to RTS in synthetic RAM.

Vary the same player state across five tile layouts. Check all horizontal
fields before the wall handler, the handler's correction and its final
position in the path. Only ordinary and coin returns are expected. A
different tail, timeout or unmatched return is an error. No movie is used.
The pre_* fields repeat the entry values when no wall runs. With
--from-direction, run $B141 to $B15D with scrolling unlocked and locked.
The input X and velocity describe the end of ordinary movement.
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


def transit(cpu, start, direction, locked, clamp_to):
    """Run continuously to background entry, checking the player's sprite path."""
    m = cpu.memory
    x, v, face, saved = start
    vx = v // 256
    moving = 1 if vx > 0 else 2 if vx < 0 else direction
    delta = x//256 - (x-16*vx)//256
    scroll = 0 if locked else max(0, delta)
    m[0x723], m[0x6ff] = locked, delta % 256
    y = m[0xce]
    cpu.pc = 0xb141
    route = []
    for _ in range(512):
        pc = cpu.pc
        if pc in (0xb14c, 0xaf93, 0xb013, 0xf180, 0xf1c1, 0xf1d1, 0xf12a,
                  0xf173, 0xf17c, 0xe29c, 0xdc64):
            route.append(pc)
        if pc == 0xb14c and (m[0x45] != moving or fields(m) != start):
            raise ValueError(("direction update", start, moving, m[0x45], fields(m)))
        if pc in (0xf1c1, 0xf1d1, 0xf173, 0xf17c) and cpu.y != 0:
            raise ValueError(("wrong sprite index", pc, cpu.y))
        if pc == 0xdc64:
            break
        cpu.step()
    else:
        raise ValueError(("missed background", hex(cpu.pc)))
    path = [0xb14c, 0xaf93]
    if clamp_to is not None:
        path.append(0xb013)
    path.extend((0xf180, 0xf1c1, 0xf1d1, 0xf12a, 0xf173, 0xf17c, 0xe29c, 0xdc64))
    left = 341 + scroll
    # With no pad direction, either edge clamp clears the speed byte.
    pos = x if clamp_to is None else 256*clamp_to + x%256
    speed = v if clamp_to is None else v%256
    observed = (fields(m), m[0x45], m[0x775], 256*m[0x71a]+m[0x71c],
                256*m[0x71b]+m[0x71d], m[0x3ad], m[0x3b8], cpu.sp)
    expected = ((pos, speed, face, saved), moving, scroll, left, left+255,
                pos//256-left, y, 0xfb)
    if route != path or observed != expected:
        raise ValueError(("transit", start, locked, route, observed, expected))
    return (locked, delta, m[0x775], m[0x45], m[0x3ad], m[0x3b8], int(0xb013 in route))


def trial(cpu, layout, x, y, vy, vx, direction, frac, force, saved, face, slot,
          *, locked=None, clamp_to=None):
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
    m[PAGE], m[PIXEL] = divmod(x, 256)
    m[FRACTION] = frac
    m[SPEED], m[FORCE], m[ABSOLUTE] = vx % 256, force, saved
    m[0xb5], m[0xce], m[0x9f], m[0x1d] = 1, y, vy % 256, 1 if vy < 0 else 2
    m[0x45], m[0x33], m[0x490], m[0x3ee] = direction, face, 255, slot
    cpu.pc, cpu.sp, cpu.x, cpu.y, cpu.a, cpu.p = 0xdc64, 0xfd, 0, 0, 0, cpu.UNUSED
    m.writes.clear()
    extra = ()
    if locked is None:
        cpu.stPushWord(0x7fff)
        stop = 0x8000
    else:
        stop = 0xb15d
        extra = transit(cpu, fields(m), direction, locked, clamp_to)
        if clamp_to is not None:
            m.writes.clear()
    start = fields(m)
    before = start
    origin, side, walls, coin, block = "none", 0, 0, 0, 0
    last = None
    wall_start = None
    for _ in range(1500):
        if cpu.pc == stop and cpu.sp == 0xfd:
            break
        if cpu.pc in (0xde0e, 0xde2e):
            raise ValueError(("unexpected axe or climb", layout, x, y))
        if cpu.pc == 0xde05:
            coin += 1
        if cpu.pc == 0xbced:
            block += 1
        if cpu.pc == ENTRY:
            if extra and m[0x45] != extra[3]:
                raise ValueError(("wrong movement direction at wall", extra, m[0x45]))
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

    vx = start[1] // 256
    dx = -256 if side == 1 and vx >= 0 else 256 if side == 2 and vx <= 0 else 0
    expected = start[0]+dx, force if dx else start[1], face, saved
    actual = fields(m)
    # These marks apply only when the wall handler actually ran.
    impact = bool(walls and m[0] == 255 and m[SPEED] == 0)
    push = bool(walls and m[0] == 0 and m[0x785] == 16 and m[SPEED] == 0)
    if (impact, push) != (dx == -256, dx == 256):
        raise ValueError(("incorrect wall mark", side, vx, dx, impact, push))
    horizontal = (SPEED, FORCE, PAGE, PIXEL, FRACTION, 0x33, ABSOLUTE)
    before_writes = sum(addr in horizontal for addr, _ in m.writes[:wall_start])
    if extra and m[0x45] != extra[3]:
        raise ValueError(("movement direction changed during background", extra, m[0x45]))
    ok = (walls <= 1 and origin != "other" and (not walls or side in (1, 2))
          and not (walls and coin) and not before_writes and start == before and actual == expected)
    result = origin, walls, side, coin, block, before_writes, *start, *before, *actual, ok
    return result, extra


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--seed", type=int, default=SEED)
    parser.add_argument("--from-direction", action="store_true",
                        help="start at $B141 and include both scrolling states")
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU(memory=Memory(prg))
    suffix = " locked delta scroll moving rel_x rel_y clamped" if args.from_direction else ""
    print(("seed layout x y vy vx direction frac force saved face slot origin walls side "
          "coin block pre_writes start_x start_v start_face start_saved pre_x pre_v pre_face pre_saved "
          "out_x out_v out_face out_saved match" + suffix).replace(" ", "\t"))
    counts = Counter()
    controls = set()
    locks = (0, 1) if args.from_direction else (None,)
    for case, locked in product(cases(args.seed), locks):
        result, extra = trial(cpu, *case, locked=locked)
        print(args.seed, *case, *result, *extra, sep="\t")
        origin, walls, side, coin, block = result[:5]
        counts["cases"] += 1
        counts["failures"] += not result[-1]
        if args.from_direction:
            counts["scrolled"] += extra[2] > 0
            counts["clamped"] += extra[-1]
        if origin == "none":
            origin = "coin" if coin else "ordinary"
        counts[origin] += 1
        counts["block"] += block
        if walls:
            controls.add((side, result[6] != result[-5]))
            counts["push" if result[-5] > result[6] else
                   "impact" if result[-5] < result[6] else "pass"] += 1
        if case[0] == "empty" and (walls or block or coin):
            raise ValueError(("unexpected empty map contact", case))
    print(dict(counts), file=sys.stderr)
    if counts["cases"] != 7560*len(locks) or counts["failures"]:
        raise SystemExit(1)
    if controls != set(product((1, 2), (False, True))) or not all(
            counts[name] for name in ("ordinary", "foot", "side", "coin", "block")):
        raise ValueError(("missing controls", controls))

    if args.from_direction:
        if counts["clamped"] or not counts["scrolled"]:
            raise ValueError(("camera controls", counts))
        # With edges 341 and 596, one pixel beyond the right edge
        # selects the left clamp. Pixel 596 still selects the right.
        for (x, edge), (vx, frac) in product(
                ((340, 341), (596, 580), (597, 341)), ((17, 240), (-40, 0))):
            result, extra = trial(cpu, "empty", x, 144, 0, vx, 2, frac, 125, 39, 1, 0,
                                  locked=1, clamp_to=edge)
            if not result[-1] or not extra[-1]:
                raise ValueError(("missed clamp control", result))
            print("clamp control", x, vx, frac, result[6]//256, result[7], file=sys.stderr)

    # Redirect the handler's final mask store to the saved speed instead.
    case = ("column", 474, 172, 2, 1, 1, 32, 64, 0, 2, 0)
    good, _ = trial(cpu, *case, locked=locks[0])
    m = cpu.memory
    if not good[-1] or good[1] != 1 or m[0xdf88:0xdf8a] != [0x90, 4]:
        raise ValueError(("missing mutation baseline", good))
    m[0xdf88:0xdf8a] = [0, 7]
    try:
        bad, _ = trial(cpu, *case, locked=locks[0])
    finally:
        m[0xdf88:0xdf8a] = [0x90, 4]
    if bad[-1] or bad[:-2] != good[:-2] or bad[-2] == good[-2]:
        raise ValueError(("missed saved speed mutation", good, bad))
    print("saved speed mutation detected", good[-2], bad[-2], file=sys.stderr)


if __name__ == "__main__":
    main()
