"""Emit QuickNES opening acceleration observations for NTSC World 1-1."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice
import json
from pathlib import Path
import sys
import tempfile

from dash_samples import openings
from hop_search import state_api
from replay import read_rom, replay


OPENING = 194
TICKS = 32
A, B, SELECT, START, UP, DOWN, LEFT, RIGHT = 256, 1, 4, 8, 16, 32, 64, 128
PAD_BITS = (A, B, SELECT, START, UP, DOWN, LEFT, RIGHT)
ALLOWED = A | B | SELECT | UP | DOWN | LEFT | RIGHT


def nes_pad(mask):
    return sum(0x80 >> i for i, bit in enumerate(PAD_BITS) if mask & bit)


def signed(byte):
    return (byte + 128) % 256 - 128


def position(ram):
    return (signed(ram[0x6D]) * 256 + ram[0x86]) * 256 + ram[0x0400]


def observe(ram):
    return (
        ram[0x06FC], position(ram), signed(ram[0x57]) * 256 + ram[0x0705], ram[0x0700],
        ram[0x33], ram[0x45], ram[0x0703], ram[0x0783], ram[0x1D], ram[0x0490] & 3,
    )


def cases(boot):
    for name, pads in openings():
        if pads[:OPENING] != boot:
            raise ValueError(f"{name}: dash input uses a different cold boot")
        yield name, pads[OPENING:OPENING + TICKS]
    for mask in range(512):
        if not mask & ~ALLOWED:
            yield f"hold-{mask}", [(mask, 0)] * TICKS
    transitions = (
        (LEFT | RIGHT, 0), (LEFT | RIGHT | B, 0), (LEFT | RIGHT | A, 0),
        (LEFT | RIGHT | B | A, 0), (LEFT | RIGHT | B | DOWN, 0),
        (LEFT | RIGHT | B | DOWN | A, 0), (LEFT, LEFT | B), (RIGHT, RIGHT | B),
        (LEFT | B, 0), (RIGHT | B, 0), (A, 0),
        (DOWN, 0), (LEFT | DOWN, 0), (RIGHT | DOWN, 0), (LEFT | RIGHT | UP, 0),
    )
    for length in range(31):
        for lead in (RIGHT | B, LEFT | B):
            for turn, suffix in transitions:
                masks = [lead] * length + [turn] + [suffix] * (TICKS - length - 1)
                yield f"turn-{lead}-{length}-{turn}-{suffix}", [(mask, 0) for mask in masks]


def validate(name, rows, pads, totals):
    for tick, (old, new, (raw, _)) in enumerate(zip(rows, rows[1:], pads), 1):
        encoded = nes_pad(raw)
        saved = new[0x06FC]
        repeats = bool(encoded & old[0x074A] & 0x30)
        expected_saved = encoded & (0xCF if repeats else 0xFF)
        if saved != expected_saved:
            totals["saved pad mismatch"] += 1
            print(json.dumps({"case": name, "tick": tick, "encoded": encoded,
                              "saved": saved, "expected": expected_saved}), file=sys.stderr)
        elif saved != encoded:
            totals["filtered Select"] += 1

        facing_input = saved & 3
        if old[0x1D] == 0 and saved & 4:
            facing_input = 0
        launched = saved & 0x80 != 0 and old[0x0D] & 0x80 == 0
        refresh = (
            old[0x1D] == 0 and not launched and saved & 0x40 != 0 and facing_input == old[0x45]
        )
        expected_timer = 10 if refresh else max(0, old[0x0783] - 1)
        if new[0x0783] != expected_timer:
            totals["timer mismatch"] += 1
            print(json.dumps({"case": name, "tick": tick, "pad": saved,
                              "previous_state": old[0x1D], "previous_moving": old[0x45],
                              "timer": new[0x0783], "expected": expected_timer}), file=sys.stderr)
        elif refresh:
            totals["timer refreshes"] += 1
        elif old[0x0783]:
            totals["timer decrements"] += 1
        if ((new[0x0770], new[0x0772], new[0x075F], new[0x075C], new[0x0E]) != (1, 3, 0, 0, 8)
                or new[0x09] != (old[0x09] + 1) % 256):
            raise ValueError(f"{name}: tick {tick} left ordinary movement")


def measure(core_path, path, rom):
    boot = [(0, 0)] * OPENING
    boot[39] = (START, 0)
    calibration = [(RIGHT | B, 0)] * 16 + [(LEFT | RIGHT, 0)] + [(0, 0)] * 15
    core = state_api(core_path)
    ram = None
    fresh = []

    def capture(_, view):
        nonlocal ram
        ram = view

    for frame, _ in enumerate(replay(core_path, path, rom, boot + calibration,
                                     after_frame=capture), 1):
        if frame >= OPENING:
            fresh.append(bytes(ram))
    root = fresh[0]
    expected_root = (0, 40 * 256, 0, 0, 1, 0, 0, 0, 0, 3)
    if (
        len(fresh) != TICKS + 1 or observe(root) != expected_root
        or (root[0x0770], root[0x0772], root[0x075F], root[0x075C], root[0x0E], root[0xCE])
        != (1, 3, 0, 0, 8, 176)
    ):
        raise ValueError(f"unexpected opening at frame {OPENING}: {observe(root)}")

    pending = deque(boot)

    def schedule():
        while pending:
            yield pending.popleft()

    totals = Counter()
    minimum = (position(root), "", 0)
    seed_minimum = minimum
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as stream:
        for _ in islice(stream, OPENING):
            pass
        if bytes(ram) != root:
            raise ValueError("save-run root differs from fresh calibration")
        size = core.retro_serialize_size()
        if not size:
            raise ValueError("core did not provide a save-state size")
        saved = c.create_string_buffer(size)
        if not core.retro_serialize(saved, size):
            raise ValueError("could not save opening state")

        def run(pads):
            if not core.retro_unserialize(saved, size) or bytes(ram) != root:
                raise ValueError("could not restore opening state")
            pending.extend(pads)
            rows = [bytes(ram)]
            for _ in pads:
                next(stream)
                rows.append(bytes(ram))
            return rows

        if run(calibration) != fresh:
            raise ValueError("restored reference differs from fresh calibration")
        for name, pads in cases(boot):
            if len(pads) != TICKS:
                raise ValueError(f"{name}: expected {TICKS} movement inputs")
            rows = run(pads)
            validate(name, rows, pads, totals)
            totals["cases"] += 1
            for tick, row in enumerate(rows):
                observed = observe(row)
                x = observed[1]
                minimum = min(minimum, (x, name, tick))
                if name.startswith("seed"):
                    seed_minimum = min(seed_minimum, (x, name, tick))
                if x // 256 == 0:
                    totals["left edge samples"] += 1
                print(name, tick, *observed, row[0x0D], row[0x70E],
                      row[0x450], row[0x456], row[0x702] + 256 * row[0x701])
        if run(calibration) != fresh:
            raise ValueError("final restored reference differs from fresh calibration")

        # Calibrate the left-screen clamp separately from the 32-tick sample
        # budget, even if no short branch reaches it.
        past_edge = run([(LEFT | B, 0)] * 72)
        contact = next((i for i, row in enumerate(past_edge) if position(row) // 256 == 0), None)
        if contact is None or any(position(row) // 256 != 0 for row in past_edge[contact:]):
            raise ValueError("extended left-run control did not stay at left screen edge")

    print(json.dumps({
        "counts": dict(totals), "root": observe(root), "minimum_x": minimum,
        "seed_minimum_x": seed_minimum, "extended_left_edge_tick": contact,
        "extended_left_edge_x": position(past_edge[contact]),
    }), file=sys.stderr)
    return totals["saved pad mismatch"] + totals["timer mismatch"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    try:
        with tempfile.TemporaryDirectory(prefix="smb-accel-samples-") as directory:
            path = Path(directory) / "game.nes"
            path.write_bytes(rom)
            failures = measure(args.core, path, rom)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    if failures:
        parser.exit(1, f"{failures} controller or timer mismatches\n")
