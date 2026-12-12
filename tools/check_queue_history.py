"""Audit consecutive ordinary 1-1 entries in check_graphics_entry.py output."""

import argparse
from collections import Counter
from pathlib import Path

from check_area_cycle import CORE, expected


def interval(rows, fields, bypass):
    first, last = rows[0], rows[-1]
    by_pc = {}
    for row in rows[1:]:
        by_pc.setdefault(row[0], []).append(row)
    before, = by_pc[0x80C6]
    after, = by_pc[0x80DE]
    if last[16] >= 8 or after[6] != last[6]:
        raise ValueError("unexpected task or cursor after reset")
    if before[12] != 6:
        if last[6] != 0:
            raise ValueError("missed primary clear")
        return 0, 0, "primary"
    gate, = by_pc[0xAF6F]
    if first[16] != gate[16] or (first[18] + 1) % 8 != last[18] % 8:
        raise ValueError("task or phase mismatch")
    next_task, ctrl, dest, _ = expected(gate[16], gate[17], gate[12], 6)
    if next_task != last[16] or ctrl != 6 or dest == CORE:
        raise ValueError("secondary reset inconsistent with parser")
    bypass += int(gate[12] == 6)
    draws = len(by_pc.get(0x8A6D, []))
    calls = len(by_pc.get(0x8F11, []))
    fields += calls
    if draws > 1 or fields + bypass > 4 or bypass > 3:
        raise ValueError(("excess calls", draws, fields, bypass))
    palette = by_pc.get(0x89E1, [])
    if len(palette) > 1 or any(row[18] % 8 != first[18] % 8 for row in palette):
        raise ValueError("palette phase mismatch")
    changed = Counter(row[14] for row in rows[1:] if row[6] != row[15])
    if changed - Counter({0x863F: draws, 0x8F5B: calls, 0x8A26: len(palette)}):
        raise ValueError(("unexplained cursor changes", changed, draws, calls))
    cap = first[6] + 10 * draws + 9 * calls + 7 * int(first[18] % 8 == 0)
    if last[6] > cap or last[6] != before[6]:
        raise ValueError("cursor growth mismatch")
    return fields, bypass, "secondary"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    args = parser.parse_args()
    stats = Counter()
    errors = Counter()
    rows = []
    previous_seed = None
    with args.trace.open() as source:
        header = next(source).split()
        if header[-1] != "counter":
            raise ValueError("expected the current QuickNES trace format")
        for line in source:
            seed, frame, _, *row = (int(x, 0) for x in line.split())
            if seed != previous_seed:
                rows = []
                previous_seed = seed
            rows.append(row)
            if row[:6] != [0xDC64, 1, 3, 0, 0, 8]:
                continue
            block = seed // 64 * 64
            try:
                if rows[0][:6] != row[:6] or len(rows) == 1:
                    fields = bypass = 0
                    stats[block, "initial"] += 1
                    if row[6] != 0 or row[16] >= 8:
                        raise ValueError("initial condition")
                elif frame != prior + 1:
                    stats[block, "gap"] += 1
                    fields = bypass = 0
                    if row[6] != 0:
                        raise ValueError("nonempty restart after gap")
                else:
                    fields, bypass, kind = interval(rows, fields, bypass)
                    stats[block, kind] += 1
            except (ValueError, KeyError) as exc:
                errors[str(exc)] += 1
                if errors[str(exc)] == 1:
                    print(seed, frame, exc)
            prior = frame
            rows = [row]
    print(stats)
    if errors or not stats:
        raise ValueError(errors)


if __name__ == "__main__":
    main()
