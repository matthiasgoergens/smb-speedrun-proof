"""Emit QuickNES traces of small-player NTSC World 1-1 jumps."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from dataclasses import dataclass
from itertools import groupby, islice
import json
from pathlib import Path
import random
import sys
import tempfile

from hop_search import state_api
from replay import read_movie, read_rom, replay


A, B, LEFT, RIGHT, UP, DOWN = 256, 1, 64, 128, 16, 32
BUTTONS = A | B | LEFT | RIGHT | UP | DOWN
OPENING = 194
HORIZON = 72
ROOTS = (
    ("run-0", 0, 0, 0), ("run-4", RIGHT | B, 4, 3), ("run-12", RIGHT | B, 12, 10),
    ("run-20", RIGHT | B, 20, 18), ("run-24", RIGHT | B, 24, 21),
    ("run-28", RIGHT | B, 28, 25), ("run-32", RIGHT | B, 32, 28),
    ("run-40", RIGHT | B, 40, 35), ("walk-28", RIGHT, 28, 17),
    ("walk-40", RIGHT, 40, 24),
)


def signed(byte):
    return (byte + 128) % 256 - 128


@dataclass(frozen=True)
class Row:
    y: int
    velocity: int
    absolute: int
    state: int
    engine: int
    gravity: int
    collision: int
    valid: bool

    @classmethod
    def read(cls, ram):
        page = signed(ram[0xB5]) - 1
        return cls(
            (page * 256 + ram[0xCE]) * 256 + ram[0x0416],
            signed(ram[0x9F]) * 256 + ram[0x0433], ram[0x0700], ram[0x1D], ram[0x0E],
            ram[0x0709], ram[0x0490],
            (ram[0x0770], ram[0x0772], ram[0x075F], ram[0x075C], ram[0x0754])
            == (1, 3, 0, 0, 1),
        )


def schedules():
    for steer in (0, RIGHT, RIGHT | B):
        for hold in range(1, 36):
            yield f"hold-{steer}-{hold}", [steer | A] * hold + [steer] * (HORIZON - hold)
    for gap in range(1, 9):
        for steer in (0, LEFT, RIGHT | B):
            sequence = [steer | A] + [steer] * gap + [steer | A] * 20
            yield f"repress-{steer}-{gap}", sequence + [steer] * (HORIZON - len(sequence))
    for seed in range(24):
        rng = random.Random(seed)
        masks = [A | (rng.randrange(512) & BUTTONS)]
        while len(masks) < HORIZON:
            mask = rng.choice((0, A, RIGHT | B, LEFT, rng.randrange(512) & BUTTONS))
            masks.extend([mask] * rng.randint(1, 7))
        yield f"seed-{seed}", masks[:HORIZON]


def jump_class(absolute):
    if absolute < 16:
        return "slow", -1024
    if absolute < 25:
        return "medium", -1024
    return "fast", -1280


def analyse(frames, ground):
    rows = list(map(Row.read, frames))
    kind, initial = jump_class(rows[0].absolute)
    reason = "horizon"
    first_low = None
    discrepancy = None
    descending_window = 0
    for tick, current in enumerate(rows[1:], 1):
        previous = rows[tick - 1]
        expected_y = ground * 256 + initial if tick == 1 else previous.y + previous.velocity
        expected_v = (initial if tick == 1 else previous.velocity) + current.gravity
        # The ROM compares the integer speed and fraction separately. It can
        # retain a speed of 5 with a fraction below $80.
        if expected_v // 256 >= 4 and expected_v % 256 >= 128:
            expected_v = 1024
        descending = current.velocity > 0 and 165 * 256 <= current.y < 176 * 256
        if descending:
            descending_window += 1
            if descending_window == 1 and current.velocity < 1024:
                first_low = [tick, current.y, current.velocity]
        if not current.valid or current.engine != 8:
            reason = f"engine-{current.engine}"
        elif tick == 1 and (current.state != 1 or current.velocity >= 0):
            reason = "no jump"
        elif current.state == 0:
            if current.y // 256 == 176 and current.velocity == 0 and expected_y >= 176 * 256:
                reason = "floor"
            else:
                reason = "other landing"
        elif current.y != expected_y or current.velocity != expected_v:
            reason = "vertical intervention"
            discrepancy = {"expected_y": expected_y, "expected_v": expected_v,
                           "observed_y": current.y, "observed_v": current.velocity}
        else:
            continue
        rows = rows[:tick + 1]
        break
    return rows, kind, reason, descending_window, first_low, discrepancy


def emit(name, frames, ground, inputs, totals):
    rows, kind, reason, window, low, discrepancy = analyse(frames, ground)
    for tick, row in enumerate(rows):
        pressed = tick > 0 and bool(inputs[tick-1][0] & A)
        print(name, tick, row.y, row.velocity, row.absolute, row.state, row.engine,
              int(pressed), row.collision & 3)
    totals[(kind, reason)] += 1
    if reason == "floor" and low is not None:
        totals[(kind, "floor with low-speed descending sample")] += 1
    totals[(kind, f"window ticks {window}")] += 1
    print(json.dumps({
        "name": name, "class": kind, "launch_absolute": rows[0].absolute,
        "reason": reason, "end_tick": len(rows) - 1, "descending_window_ticks": window,
        "first_low_descending": low, "discrepancy": discrepancy,
        "inputs": [[mask, len(list(group))] for mask, group in
                   groupby(pad for pad, _ in inputs)],
    }), file=sys.stderr)
    return reason, len(rows) - 1


def measure(core_path, path, rom, name, prefix, reference, ground, absolute, cases, totals):
    core = state_api(core_path)
    fresh = []
    ram = None

    def capture(_, view):
        nonlocal ram
        ram = view

    for tick, _ in enumerate(replay(core_path, path, rom, prefix + reference,
                                   after_frame=capture), 1):
        if tick >= len(prefix):
            fresh.append(bytes(ram))
    root = Row.read(fresh[0])
    if not root.valid or (root.y // 256, root.velocity, root.absolute, root.state, root.engine) != (
        ground, 0, absolute, 0, 8,
    ):
        raise ValueError(f"{name}: unexpected launch root {root}")
    if len(fresh) != len(reference) + 1:
        raise ValueError(f"{name}: truncated fresh calibration")
    result = emit(f"{name}-reference", fresh, ground, reference, totals)
    if name == "run-0" and result != ("floor", 21):
        raise ValueError(f"{name}: standing A tap did not land on tick 21")
    if result[0] == "no jump":
        raise ValueError(f"{name}: reference failed to jump")

    pending = deque(prefix)

    def schedule():
        while pending:
            yield pending.popleft()

    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as stream:
        for _ in islice(stream, len(prefix)):
            pass
        if bytes(ram) != fresh[0]:
            raise ValueError(f"{name}: save-run root differs from fresh calibration")
        size = core.retro_serialize_size()
        if not size:
            raise ValueError(f"{name}: core did not provide a save-state size")
        saved = c.create_string_buffer(size)
        if not core.retro_serialize(saved, size):
            raise ValueError(f"{name}: could not save launch root")

        def run(inputs):
            if not core.retro_unserialize(saved, size) or bytes(ram) != fresh[0]:
                raise ValueError(f"{name}: could not restore launch root")
            pending.extend(inputs)
            frames = [bytes(ram)]
            for _ in inputs:
                next(stream)
                frames.append(bytes(ram))
            return frames

        if run(reference) != fresh:
            raise ValueError(f"{name}: restored reference differs from fresh calibration")
        for label, masks in cases:
            inputs = [(mask, 0) for mask in masks]
            emit(f"{name}-{label}", run(inputs), ground, inputs, totals)
        if run(reference) != fresh:
            raise ValueError(f"{name}: final restored reference mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    parser.add_argument("happylee", type=Path)
    parser.add_argument("maru", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    totals = Counter()
    try:
        movies = {}
        for label in ("happylee", "maru"):
            movie = read_movie(getattr(args, label), rom)
            if len(movie) < 1310 or any(left or right for left, right in movie[:2]):
                raise ValueError(f"{label}: expected full movie with two leading neutral rows")
            movies[label] = movie[2:]
        with tempfile.TemporaryDirectory(prefix="smb-gravity-samples-") as directory:
            path = Path(directory) / "game.nes"
            path.write_bytes(rom)
            for name, mask, length, absolute in ROOTS:
                prefix = movies["happylee"][:OPENING] + [(mask, 0)] * length
                reference = [(A, 0)] + [(0, 0)] * (HORIZON - 1)
                measure(args.core, path, rom, name, prefix, reference, 176, absolute,
                        schedules(), totals)
            for label, fork in (("happylee", 1230), ("maru", 1235)):
                movie = movies[label]
                measure(args.core, path, rom, f"{label}-staircase", movie[:fork],
                        movie[fork:fork + HORIZON], 48, 40, (), totals)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps({"type": "summary", "counts": [
        [kind, event, count] for (kind, event), count in sorted(totals.items())
    ]}), file=sys.stderr)
    if not all(totals[(kind, "floor")] for kind in ("slow", "medium", "fast")):
        parser.exit(1, "unobstructed jump coverage is missing a speed class\n")


if __name__ == "__main__":
    main()
