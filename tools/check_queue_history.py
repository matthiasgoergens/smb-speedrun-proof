"""Audit consecutive ordinary 1-1 entries in check_graphics_entry.py output."""

import argparse
from collections import Counter
from pathlib import Path

from check_area_cycle import CORE, expected


def check_changes(rows):
    # A write is observed at the next instruction fetch. Consume the
    # preceding call before handling any new entry at that same fetch.
    pending = {}
    writers = {0x8A6D: 0x863F, 0x8F11: 0x8F5B, 0x89E1: 0x8A26}
    for row in rows[1:]:
        pc, cursor, previous, old = row[0], row[6], row[14], row[15]
        if cursor != old:
            call = pending.pop(previous, None)
            if call is None or call[6] != old:
                raise ValueError(("unmatched writer", hex(previous), old, cursor))
            if previous == 0x863F and cursor != old + 10:
                raise ValueError("block cursor increment")
            if previous == 0x8F5B and cursor - old not in (5, 6, 9):
                raise ValueError("field cursor increment")
            if previous == 0x8A26 and (call[18] % 8 or old > 48 or cursor != old + 7):
                raise ValueError("palette cursor increment")
        if pc in writers:
            if pc != 0x89E1 and row[7] > 1:
                raise ValueError("invalid player at writer")
            pending[writers[pc]] = row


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
    check_changes(rows)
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
    controls = set()
    previous_seed = None
    seeds = set()
    prior = None
    with args.trace.open() as source:
        header = next(source).split()
        if header[-1] != "counter":
            raise ValueError("expected the current QuickNES trace format")
        for line in source:
            seed, frame, _, *row = (int(x, 0) for x in line.split())
            if seed != previous_seed:
                rows = []
                prior = None
                previous_seed = seed
            rows.append(row)
            if row[:6] != [0xDC64, 1, 3, 0, 0, 8]:
                continue
            block = seed // 64 * 64
            try:
                if prior is None:
                    seeds.add(seed)
                    fields = bypass = 0
                    stats[block, "initial"] += 1
                    if row[6] != 0 or row[16] >= 8:
                        raise ValueError("initial condition")
                elif frame != prior + 1:
                    stats[block, "gap"] += 1
                    fields = bypass = 0
                    if row[6] != 0 or row[16] >= 8:
                        raise ValueError("invalid restart after gap")
                    if not any(r[0] == 0x80C6 and r[12] != 6 for r in rows):
                        raise ValueError("gap without primary clear")
                else:
                    fields, bypass, kind = interval(rows, fields, bypass)
                    stats[block, kind] += 1
                    if kind == "secondary":
                        for entry, store in ((0x8A6D, 0x863F), (0x8F11, 0x8F5B), (0x89E1, 0x8A26)):
                            if entry in controls or not any(
                                    r[14] == store and r[6] != r[15] for r in rows[1:]):
                                continue
                            try:
                                check_changes([r for r in rows if r[0] != entry])
                            except ValueError:
                                controls.add(entry)
                            else:
                                raise ValueError(("missed removed call", hex(entry)))
            except (ValueError, KeyError) as exc:
                errors[str(exc)] += 1
                if errors[str(exc)] == 1:
                    print(seed, frame, exc)
            prior = frame
            rows = [row]
    print(stats)
    if seeds != set(range(1088, 1472)):
        raise ValueError("missing or unexpected schedules")
    if controls != {0x8A6D, 0x8F11, 0x89E1}:
        raise ValueError("missing writer controls")
    if errors or not stats:
        raise ValueError(errors)


if __name__ == "__main__":
    main()
