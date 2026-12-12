"""Test NTSC cold-start timing from generated QuickNES inputs.

The unit is one controller schedule from power-on. The primary result
is the earliest post-frame 1-1 control among all schedules. One frame
before 194 would challenge the proposed bound. No movie or state restore.

Use one Start pulse on each port separately at every frame 1..85. Also
hold each Start-containing mask on each port, including A, Select and
opposing directions. Follow up with those masks as pulses at frame 32
to separate held-button suppression from menu filtering. Include neutral,
simultaneous and staggered presses to test the title menu. Input masks
use libretro button IDs. Hold tests
run through frame 85, then release all buttons. Retain the complete
post-frame trace for 280 frames for every schedule, including those
without control. A miss means censored at 280. The schedules can share
transitions and the minimum does not cover arbitrary input sequences.
"""

import argparse
import csv
from pathlib import Path
import sys
import tempfile

from replay import BUTTON_IDS, read_rom, replay


START = 1 << 3
SELECT = 1 << 2
A = 1 << 8
LAST = 85
END = 280
FIELDS = {
    "mode": 0x770, "task": 0x772, "screen": 0x73c, "phase": 0x77f,
    "timer": 0x7a0, "engine": 0x0e, "columns": 0x71e,
    "counter": 0x09, "timer_control": 0x747,
    "world": 0x75f, "level": 0x75c, "two_player": 0x77a,
    "pad1": 0x6fc, "pad2": 0x6fd, "random_high": 0x7a7, "random_low": 0x7a8,
}


def schedules():
    yield "neutral", {}
    for port in (1, 2):
        def pair(mask):
            return (mask, 0) if port == 1 else (0, mask)

        for t in range(1, LAST+1):
            yield f"pulse-{port}-{t}", {t: pair(START)}
        allowed = sum(1 << i for i in BUTTON_IDS)
        for mask in range(allowed+1):
            if mask & START and not mask & ~allowed:
                yield f"hold-{port}-{mask}", dict.fromkeys(range(1, LAST+1), pair(mask))
                if mask != START:
                    yield f"mask-{port}-{mask}", {32: pair(mask)}
    for label, buttons in (("both", (START, START)), ("split-select", (START, SELECT)),
                           ("split-a", (A, START)), ("split-right", (START, 128))):
        yield label, dict.fromkeys(range(1, LAST+1), buttons)
        yield f"pulse-{label}", {32: buttons}
    for gap in (1, 2, 20):
        yield f"menu-{gap}", {40: (SELECT, 0), 40+gap: (START, 0)}


def columns(elapsed):
    """$071E counts down 11..0 on screen 8, then wraps once."""
    return 11-max(0, elapsed) if elapsed < 12 else 255


def check(label, pads, rows, load, first):
    """Test the cut points inferred from the one-button pulse sweep."""
    if len(rows) != END+1:
        raise ValueError(("truncated", label, len(rows)))
    for t in range(6, 32):
        task = 1 if t < 30 else t-28
        screen = (0, 1, 2, 3, 4, 6)[t-6] if t < 12 else min(14, max(8, t-15))
        if rows[t] != (0, task, screen, (26-t) % 21, 0, 0, columns(t-12)):
            raise ValueError(("title", label, t, rows[t]))
    # For these schedules only, a fresh Start on either pad can be
    # combined with A. Held presses from boot have no fresh edge.
    expected = next((t for t, (a, b) in enumerate(pads, 1)
                     if t >= 32 and (a | b) in (START, START | A)
                     and not (pads[t-2][0] | pads[t-2][1]) & START), None)
    if load != expected:
        raise ValueError(("menu", label, load, expected))
    if load is None:
        if first:
            raise ValueError(("no load", label))
        return
    phase = (40-load) % 21
    card = load+8
    # Seven timer decrements. On the last one the screen advances
    # and reloads the timer before the post-frame RAM sample.
    end = card + phase + 1 + 6*21
    if first != end+19:
        raise ValueError(("control", label, first, end+19))
    for t in range(load, first+1):
        mode, task, screen, timer_phase, timer, engine, count = rows[t]
        if t >= load+2 and count != columns(t-end):
            raise ValueError(("columns", label, t, rows[t]))
        if (mode, timer_phase) != (1, (phase+card-t-int(t < load+2)) % 21):
            raise ValueError(("phase", label, t, rows[t]))
        if t < card:
            wanted = (14, 0, 0, 1, 2, 3, 4, 6)[t-load]
            if (task, screen) != (int(t >= load+2), wanted):
                raise ValueError(("intro", label, t, rows[t]))
        elif t < end:
            if (task, screen, timer) != (1, 7, 1+(end-1-t)//21):
                raise ValueError(("card", label, t, rows[t]))
        else:
            i = t-end
            want_task = 1 if i < 16 else 2 if i == 16 else 3
            want_screen = 8 if i < 12 else min(12, i-3)
            want_engine = 0 if i < 18 else i-11
            if (task, screen, timer, engine) != (want_task, want_screen, 7, want_engine):
                raise ValueError(("entry", label, t, rows[t]))


def run(core, path, rom, writer, label, schedule):
    pads = [schedule.get(t, (0, 0)) for t in range(1, END+1)]
    first = load = None
    previous = None
    rows = [None]

    def sample(frame, r):
        nonlocal first, load, previous
        row = tuple(r[a] for a in FIELDS.values())
        rows.append(row[:7])
        key = row[:3]+row[4:6]
        event = ""
        if key != previous:
            event = "cut"
            previous = key
        if frame >= 3 and not load and r[0x770] == 1:
            load, event = frame, "load"
        if not first and (r[0x770], r[0x772], r[14], r[0x75f], r[0x75c]) == (1, 3, 8, 0, 0):
            first, event = frame, "control"
        writer.writerow((label, frame, *pads[frame-1], event, *row))

    for _ in replay(core, path, rom, pads, after_frame=sample):
        pass
    print(label, load, first, file=sys.stderr)
    check(label, pads, rows, load, first)
    return first


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("schedule", "frame", "input1", "input2", "event", *FIELDS))
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        results = {label: run(args.core, path, rom, writer, label, schedule)
                   for label, schedule in schedules()}
    seen = [t for t in results.values() if t is not None]
    print("schedules", len(results), "controls", len(seen), "minimum", min(seen, default=None),
          file=sys.stderr)
    if results["neutral"] or not seen or min(seen) != 194:
        raise ValueError("unexpected startup timing")


if __name__ == "__main__":
    main()
