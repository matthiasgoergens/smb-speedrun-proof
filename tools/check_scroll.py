"""Compare 1-2 scrolling with QuickNES after 45-tick input changes."""

import argparse
from collections import Counter
from pathlib import Path
import sys
import tempfile

from check_turn import CONTROL, project
from hop_search import PADS
from replay import read_movie, read_rom, replay


HORIZON = 100


def sample(r):
    x, speed, lead, task, _ = project(r)
    return (x, x//256-lead, speed, r[0x755], r[0x723], r[0x785],
            (r[0x6ff]+128) % 256-128, task)


def check(old, new):
    x, left, v, screen, lock, timer, _, task = old
    z, edge, w, _, _, _, dx, _ = new
    if task == 3 and old == new:
        return "pipe"
    expected = 0 if lock or timer > 1 or screen < 80 or dx <= 0 else (
        dx-1 if screen < 112 and dx >= 2 else dx)
    if edge-left != expected:
        return "camera"
    if z-x != 16*(w//256) or z//256-x//256 != dx:
        return "correction"
    if abs(z-x) > 640 or (v >= 0 and z-x < -32) or edge-left > max(0, dx):
        return "bound"
    return "left" if z < x else "right" if z > x else "still"


def classify(rows):
    labels = [check(old, new) for old, new in zip(rows, rows[1:])]
    for i, label in enumerate(labels):
        if label != "correction":
            continue
        x, left, *_ = rows[i]
        z, edge, w, _, _, timer, _, _ = rows[i+1]
        loss = x//256-left - (z//256-edge)
        if timer != 16 or w//256 != 0:
            continue
        if (z-x <= 128 and loss <= 1) or (z-x <= 640 and loss <= 0):
            labels[i] = "push"
        elif z-x <= 384 and loss <= 1 and i+2 < len(rows):
            q, after, speed, *_ = rows[i+2]
            if (after <= edge and speed >= 0 and
                    (-256 <= q-z <= -128 or 0 <= q-z <= 384)
                    and labels[i+1] not in ("camera", "bound", "pipe")):
                labels[i:i+2] = ["impact", "locked"]
    return labels


def run(core, path, rom, movie, start_tick, happy):
    start = CONTROL + start_tick
    base = read_movie(movie, rom)[2:start+HORIZON+2]
    counts = Counter()
    for mask in (None, *PADS):
        pads = base.copy()
        if mask is not None:
            pads[start:] = [(mask, 0)]*45 + [(129, 0)]*(HORIZON-45)
        rows = []

        def capture(frame, r):
            if frame >= start:
                rows.append(sample(r))

        for _ in replay(core, path, rom, pads, after_frame=capture):
            pass
        if len(rows) != HORIZON+1 or rows[0][2] < 0:
            raise ValueError((len(rows), rows[:1]))
        labels = classify(rows)
        if "pipe" in labels and (mask is not None or
                labels[labels.index("pipe"):] != ["pipe"]*labels.count("pipe")):
            raise ValueError(("unexpected transfer", labels))
        if happy and start_tick == 1145 and mask == 256:
            # Scroll.paired_example and two negative controls.
            if ([r[:2] for r in rows[:3]] != [(703344, 2619), (703728, 2621), (703472, 2621)]
                    or labels[:2] != ["impact", "locked"]
                    or classify(rows[:2]) != ["correction"]):
                raise ValueError(("paired example", rows[:3]))
            changed = list(rows[2])
            changed[1] += 1
            if classify([*rows[:2], changed]) != ["correction", "camera"]:
                raise ValueError("unexpected camera advance accepted")
        for i, label in enumerate(labels):
            k = start_tick+i+1
            old, new = rows[i:i+2]
            counts[label] += 1
            print(movie.name, start_tick, mask, k, label, *old, *new)
    print(movie.name, start_tick, counts, file=sys.stderr)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        results = [run(args.core, path, rom, movie, tick, movie == args.happy)
                   for movie in (args.happy, args.maru)
                   for tick in (1145, 1185)]
        for counts in results:
            if (counts["camera"] or counts["bound"] or counts["correction"]
                    or not counts["left"] or not counts["push"]):
                raise SystemExit("scroll check failed")


if __name__ == "__main__":
    main()
