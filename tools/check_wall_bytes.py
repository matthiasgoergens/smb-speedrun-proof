"""Check direction, velocity fraction and saved magnitude across 4-2 wall calls."""

from collections import Counter
import ctypes as c
from itertools import chain, product
import sys

from check_air_pair import main, map_fixture
from hop_search import PADS, state_api


def run(args, path, rom):
    core = state_api(args.core)
    wall = ((c.c_uint*3)*16384).in_dll(core, "quicknes_mask_wall")
    counts = Counter()
    values = [set(), set(), set()]
    print("pixel speed force face mode pad empty start end dir low saved dir2 low2 saved2 before after")
    cases = product(range(473, 481), (-2, 0, 1, 2, 3, 10), (0, 228, 248, 255),
                    (1, 2), (0, 1), PADS)
    with map_fixture(args, path, rom) as (ram, pending, restore, update):
        controls = ((476, 2, 248, 2, 1, pad, 1) for pad in PADS)
        grid = ((*row, 0) for row in cases)
        for case in chain(controls, grid):
            pixel, speed, force, face, mode, pad, empty = case
            restore()
            if empty:
                ram[0x500:0x6a0] = bytes(0x1a0)
            ram[0x86], ram[0x400] = pixel-256, 0
            ram[0x57], ram[0x705], ram[0x700] = speed % 256, force, abs(speed)
            ram[0x45], ram[0x33], ram[0x490] = 1, face, 255
            ram[0xce], ram[0x416], ram[0x1d] = 150-7*mode, 0, mode
            ram[0x9f], ram[0x433] = mode, 128*mode
            ram[0x67d], ram[0x784] = 0, 0
            pending.append((pad, 0))
            log, size = update()
            marks = [(i, log[i][0]) for i in range(size)
                     if log[i][0] in (0xb14c, 0xdcc1, 0xdf4b, 0xdf8a)]
            if not marks or marks[0][1] != 0xb14c:
                raise ValueError(("missing scroll call", case, marks))
            start = marks[0][0]
            before = tuple(wall[start])
            if all(pc not in (0xdf4b, 0xdf8a) for _, pc in marks):
                counts["control_miss" if empty else "no_wall"] += 1
                print(*case, start, -1, *before, -1, -1, -1, log[start][4], -1)
                continue
            if [pc for _, pc in marks] != [0xb14c, 0xdcc1, 0xdf4b, 0xdf8a]:
                raise ValueError(("unexpected path", case, marks))
            if empty:
                raise ValueError(("unexpected contact in control", case))
            end = marks[-1][0]
            after = tuple(wall[end])
            print(*case, start, end, *before, *after, log[start][4], log[end][4])
            if before != after:
                raise ValueError(("wall changed bytes", case, before, after))
            for seen, value in zip(values, before):
                seen.add(value)
            counts["clear" if log[start][4] and not log[end][4] else "other_wall"] += 1
    print(dict(counts), [len(v) for v in values], file=sys.stderr)
    if (sum(counts.values()) != 12304 or counts["control_miss"] != 16
            or not counts["clear"] or not counts["other_wall"]):
        raise ValueError("incomplete sweep or missing wall controls")
    if any(len(v) < 2 for v in values):
        raise ValueError("constant observation")


if __name__ == "__main__":
    main(run, __doc__)
