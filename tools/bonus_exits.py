"""Check low-speed hops and walk-offs from the NTSC 1-1 bonus platform."""

import argparse
from collections import Counter, deque
from contextlib import closing
import csv
import ctypes as c
from dataclasses import astuple, dataclass
from itertools import islice
import json
from pathlib import Path
import sys
import tempfile

from hop_search import state_api
from replay import read_movie, read_rom, replay


ROOTS = (("happylee", 653), ("maru", 655))
FORK_OFFSET = 77
HORIZON = 144
A, B, LEFT, RIGHT = 256, 1, 64, 128


def signed(byte):
    return (byte + 128) % 256 - 128


@dataclass(frozen=True)
class Row:
    x: int
    speed: int
    force: int
    absolute: int
    y: int
    y_subpixel: int
    vy: int
    gravity: int
    state: int
    engine: int

    @classmethod
    def read(cls, ram):
        return cls(
            (ram[0x6D] * 256 + ram[0x86]) * 256 + ram[0x0400],
            signed(ram[0x57]), ram[0x0705], ram[0x0700],
            ram[0xCE], ram[0x0416], signed(ram[0x9F]) * 256 + ram[0x0433],
            ram[0x0709], ram[0x1D], ram[0x0E],
        )


def schedules():
    for drive in (0, LEFT, LEFT | B, RIGHT, RIGHT | B, LEFT | RIGHT):
        yield f"hold-{drive}", [drive] * HORIZON
    for brake in (0, LEFT, LEFT | B, LEFT | RIGHT):
        for delay in range(1, 29):
            yield f"walk-{brake}-{delay}", [brake] * delay + [RIGHT | B] * (HORIZON - delay)
            for steer in (0, LEFT, RIGHT | B, LEFT | RIGHT):
                for hold in (1, 10):
                    pads = [brake] * delay + [steer | A] * hold
                    pads.extend([steer] * (10 - hold))
                    pads.extend([RIGHT | B] * (HORIZON - len(pads)))
                    yield f"jump-{brake}-{delay}-{steer}-{hold}", pads


def analyse(name, rows, pads, totals, details):
    start = next((
        k for k in range(1, len(rows))
        if rows[k - 1].state == 0 and rows[k - 1].y == 128
        and rows[k].state == 1 and rows[k].vy < 0 and pads[k - 1][0] & A
        and (k == 1 or not pads[k - 2][0] & A)
    ), None)
    walk = next((
        k for k in range(1, len(rows))
        if rows[k - 1].state == 0 and rows[k].state == 2
        and rows[k].x >= 173 * 256 and rows[k].y == 128 and rows[k].vy == 0
        and rows[k].x > rows[k - 1].x
    ), None)
    pipe = rows[-1].engine == 2 and rows[-1].y == 176
    if pipe:
        totals["side_pipe"] += 1
        totals["fastest_side_pipe_tick"] = min(
            len(rows) - 1, totals.get("fastest_side_pipe_tick", len(rows) - 1)
        )
    launch = "none"
    errors = []
    if start is not None:
        speed = rows[start - 1].absolute
        launch = "slow" if speed < 16 else "medium" if speed < 25 else "fast"
        totals[f"launch_{launch}"] += 1
        if pipe:
            totals[f"side_pipe_{launch}"] += 1
        if launch != "fast":
            if len(rows) < start + 21:
                errors.append({"event": "truncated low-speed jump", "tick": len(rows) - 1})
            initial, fall = (32, 112) if speed < 16 else (30, 96)
            y, v = 128 * 256, -1024
            for tick in range(start, min(len(rows), start + 21)):
                row = rows[tick]
                dx = row.x - rows[tick - 1].x
                new_y = row.y * 256 + row.y_subpixel
                totals["low_speed_ticks"] += 1
                totals["max_low_speed_dx"] = max(totals["max_low_speed_dx"], dx)
                totals["max_low_speed_absolute"] = max(
                    totals["max_low_speed_absolute"], row.absolute
                )
                if (dx > 384 or not -24 <= row.speed <= 24 or row.absolute > 24
                        or (tick < start + 20 and row.state not in (1, 2))
                        or new_y > y + v or row.vy > v + (initial if tick == start else fall)):
                    errors.append({"event": "low-speed jump", "tick": tick,
                                   "dx": dx, "speed": row.speed, "absolute": row.absolute,
                                   "state": row.state})
                y, v = new_y, row.vy
    floor = None
    if walk is not None:
        totals["walk_off"] += 1
        if pipe:
            totals["walk_off_side_pipe"] += 1
        uninterrupted = True
        for tick in range(walk + 1, len(rows)):
            old, row = rows[tick - 1], rows[tick]
            if uninterrupted and (row.vy > old.vy + 144 or row.gravity > 144 or
                                  row.y * 256 + row.y_subpixel > old.y * 256 + old.y_subpixel + old.vy):
                errors.append({"event": "walk-off gravity", "tick": tick,
                               "before": old.vy, "after": row.vy, "gravity": row.gravity})
            if row.y >= 176:
                floor = tick
                duration = floor - walk
                totals["walk_off_floor"] += 1
                totals[f"walk_off_duration_{duration}"] += 1
                if uninterrupted:
                    totals["uninterrupted_floor"] += 1
                if uninterrupted and duration < 14:
                    errors.append({"event": "early floor", "tick": floor, "duration": duration})
                break
            if uninterrupted and row.state != 2:
                totals["walk_off_interrupted"] += 1
                uninterrupted = False
    if errors:
        details.extend({"name": name, **error} for error in errors)
    if start is None:
        totals["no_platform_launch"] += 1
    if pipe and start is None:
        totals["side_pipe_no_platform_launch"] += 1
    return start, launch, walk, floor, pipe


def measure(core_path, path, rom, movie, label, root, writer):
    fork = root + FORK_OFFSET
    core = state_api(core_path)
    ram = None

    def capture(_, view):
        nonlocal ram
        ram = view

    fresh = []
    with closing(replay(core_path, path, rom, movie[:fork + HORIZON],
                        after_frame=capture)) as reference:
        for frame, _ in enumerate(reference, 1):
            if frame == root and (Row.read(ram).x, ram[0xCE], ram[0x1D], ram[0x0E]) != (
                24 * 256, 48, 2, 8,
            ):
                raise ValueError(f"{label}: unexpected bonus root")
            if frame >= fork:
                fresh.append(bytes(ram))
                if ram[0x0E] == 2:
                    break
    if len(fresh) != 35 or Row.read(fresh[0]) != Row(
        118 * 256 + 96, 40, 68 if label == "happylee" else 52, 40, 128, 248, 0, 144, 0, 8,
    ):
        raise ValueError(f"{label}: unexpected reference fork or side-pipe entry")

    pending = deque(movie[:fork])

    def schedule():
        while pending:
            yield pending.popleft()

    def emit(name, frames, pads, totals, details):
        rows = list(map(Row.read, frames))
        start, launch, walk, floor, pipe = analyse(name, rows, pads, totals, details)
        for tick, row in enumerate(rows):
            writer.writerow((
                name, tick, fork + tick, pads[tick - 1][0] if tick else None,
                *astuple(row), start, launch, walk, floor, int(pipe),
            ))

    reference_totals = Counter()
    details = []
    emit(f"{label}-reference", fresh, movie[fork:], reference_totals, details)
    if reference_totals["side_pipe_fast"] != 1:
        raise ValueError(f"{label}: expected a fast reference jump and side-pipe entry")

    totals = Counter()
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as stream:
        for _ in islice(stream, fork):
            pass
        if bytes(ram) != fresh[0]:
            raise ValueError(f"{label}: saved fork differs from fresh baseline")
        size = core.retro_serialize_size()
        if not size:
            raise ValueError(f"{label}: core did not provide a save-state size")
        saved = c.create_string_buffer(size)
        if not core.retro_serialize(saved, size):
            raise ValueError(f"{label}: could not save platform state")

        def run(pads):
            if not core.retro_unserialize(saved, size) or bytes(ram) != fresh[0]:
                raise ValueError(f"{label}: could not restore platform state")
            pending.extend(pads)
            frames = [bytes(ram)]
            for _ in range(len(pads)):
                next(stream)
                frames.append(bytes(ram))
                if ram[0x0E] != 8:
                    pending.clear()
                    break
            return frames

        reference_pads = movie[fork:fork + HORIZON]
        if run(reference_pads) != fresh:
            raise ValueError(f"{label}: restored reference differs from fresh baseline")
        for branch, masks in schedules():
            totals["branches"] += 1
            pads = [(mask, 0) for mask in masks]
            emit(f"{label}-{branch}", run(pads), pads, totals, details)
        if run(reference_pads) != fresh:
            raise ValueError(f"{label}: final restored reference mismatch")

    print(json.dumps({"movie": label, "reference": dict(reference_totals),
                      "generated": dict(totals), "anomalies": len(details)}), file=sys.stderr)
    for item in details:
        print(json.dumps(item), file=sys.stderr)
    if not all(totals[k] for k in ("launch_slow", "launch_medium", "walk_off_floor", "side_pipe")):
        raise ValueError(f"{label}: missing generated-case coverage")
    return len(details)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    parser.add_argument("happylee", type=Path)
    parser.add_argument("maru", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("name", "tick", "frame", "mask", *Row.__dataclass_fields__,
                     "launch_tick", "launch_class", "walk_off_tick", "floor_tick", "side_pipe"))
    failures = 0
    try:
        with tempfile.TemporaryDirectory(prefix="smb-bonus-exits-") as directory:
            path = Path(directory) / "game.nes"
            path.write_bytes(rom)
            for label, root in ROOTS:
                movie = read_movie(getattr(args, label), rom)
                if len(movie) < root + FORK_OFFSET + HORIZON + 2 or any(
                    left or right for left, right in movie[:2]
                ):
                    raise ValueError(f"{label}: expected full movie with two leading neutral rows")
                failures += measure(args.core, path, rom, movie[2:], label, root, writer)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    if failures:
        parser.exit(1, f"{failures} anomalous observations\n")


if __name__ == "__main__":
    main()
