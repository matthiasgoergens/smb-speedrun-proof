"""Sample ordinary and immediate NTSC World 1-1 flagpole grabs in QuickNES."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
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
REFERENCES = (
    ("happylee", 1230, 1286, 1412),
    ("maru", 1235, 1291, 1417),
)
FORK_OFFSETS = (-6, -2, 0, 1, 5, 15, 32, 42, 53)
APPROACH = 120
SLIDE = 240


def observation(ram):
    return (
        ram[0x0E], ram[0x1D], ram[0xCE], ram[0x0416], ram[0x00D4], ram[0x041C],
        ram[0x001B], ram[0x0746], ram[0x6D] * 256 + ram[0x86], ram[0x0400],
        ram[0x077F], ram[0x45], ram[0x0700], ram[0x0703],
        ram[0x0789], (ram[0x57] + 128) % 256 - 128, ram[0x0705],
    )


def playing(ram):
    return (ram[0x0770], ram[0x0772], ram[0x075F], ram[0x075C]) == (1, 3, 0, 0)


def trials():
    for direction in (0, RIGHT, RIGHT | B, LEFT, LEFT | RIGHT):
        yield f"hold-{direction}", [direction] * APPROACH
    for lead in (0, 2, 4, 8):
        for held in (1, 2, 4, 8, 12, 16, 24, 32, 40):
            for steer in (0, RIGHT, RIGHT | B, LEFT | RIGHT):
                masks = [steer] * lead + [steer | A] * held
                masks.extend([0 if steer == 0 else RIGHT | B] * (APPROACH - len(masks)))
                yield f"jump-{lead}-{held}-{steer}", masks
    for seed in range(16):
        rng = random.Random(seed)
        masks = []
        while len(masks) < APPROACH:
            mask = rng.choice((0, A, RIGHT | B, RIGHT | B | A, rng.randrange(512) & BUTTONS))
            masks.extend([mask] * rng.randint(1, 12))
        yield f"seed-{seed}", masks[:APPROACH]


def emit(name, before, trace):
    if (before[0x1B], before[0xD4], before[0x41C]) != (48, 48, 0):
        raise ValueError(f"{name}: unexpected flag state before grab")
    for tick, ram in enumerate(trace):
        print(name, tick, *observation(ram))


def measure(core_path, path, rom, movie, label, launch, grab, task2):
    fresh = [None]

    def remember(_, ram):
        fresh.append(bytes(ram))

    for _ in replay(core_path, path, rom, movie[:task2], after_frame=remember):
        pass
    first = next((f for f, ram in enumerate(fresh[1:], 1) if ram[0x0E] in (4, 5)), None)
    if (
        len(fresh) != task2 + 1 or first != grab or not playing(fresh[grab])
        or (fresh[grab][0x0E], fresh[grab][0x1D], fresh[grab][0xCE]) != (5, 3, 164)
        or fresh[task2][0x0746] != 2 or any(ram[0x0746] == 2 for ram in fresh[grab:task2])
    ):
        raise ValueError(f"{label}: fresh reference alignment failed")
    emit(f"{label}-reference", fresh[grab-1], fresh[grab:task2 + 1])
    print(json.dumps({"name": f"{label}-reference", "grab": grab, "task2": task2,
                      "engine": 5, "y": 164}), file=sys.stderr)

    totals = Counter()
    heights = {4: Counter(), 5: Counter()}
    durations = {4: Counter(), 5: Counter()}
    core = state_api(core_path)
    for offset in FORK_OFFSETS:
        fork = launch + offset
        ram = None
        pending = deque(movie[:fork])

        def capture(_, view):
            nonlocal ram
            ram = view

        def schedule():
            while pending:
                yield pending.popleft()

        with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as stream:
            for _ in islice(stream, fork):
                pass
            if bytes(ram) != fresh[fork]:
                raise ValueError(f"{label}: saved fork {fork} differs from fresh replay")
            size = core.retro_serialize_size()
            if not size:
                raise ValueError(f"{label}: core did not provide a save-state size")
            saved = c.create_string_buffer(size)
            if not core.retro_serialize(saved, size):
                raise ValueError(f"{label}: could not save fork {fork}")

            def restore():
                if not core.retro_unserialize(saved, size) or bytes(ram) != fresh[fork]:
                    raise ValueError(f"{label}: could not restore fork {fork}")

            def calibration():
                restore()
                pending.extend(movie[fork:task2])
                for frame in range(fork + 1, task2 + 1):
                    next(stream)
                    if bytes(ram) != fresh[frame]:
                        raise ValueError(f"{label}: restored reference differs on frame {frame}")

            calibration()
            for name, masks in trials():
                restore()
                case = f"{label}-fork-{fork}-{name}"
                details = {
                    "name": case, "fork": fork,
                    "approach": [[mask, len(list(group))] for mask, group in groupby(masks)],
                }
                pending.extend((mask, 0) for mask in masks)
                start = None
                problem = "approach horizon"
                for frame in range(fork + 1, fork + len(masks) + 1):
                    before = bytes(ram)
                    next(stream)
                    if playing(ram) and ram[0x0E] in (4, 5):
                        start = frame
                        break
                    if not playing(ram) or ram[0x0E] != 8:
                        problem = f"left approach in engine {ram[0x0E]}"
                        break
                pending.clear()
                totals["trials"] += 1
                if start is None:
                    totals[problem] += 1
                    print(json.dumps({**details, "problem": problem}), file=sys.stderr)
                    continue
                trace = [bytes(ram)]
                initial_engine, initial_y = ram[0x0E], ram[0xCE]
                pending.extend([(0, 0)] * SLIDE)
                problem = "slide horizon"
                for frame in range(start + 1, start + SLIDE + 1):
                    next(stream)
                    trace.append(bytes(ram))
                    if playing(ram) and ram[0x0746] == 2:
                        problem = None
                        break
                    if not playing(ram) or ram[0x0E] not in (4, 5):
                        problem = f"left slide in engine {ram[0x0E]}"
                        break
                pending.clear()
                details.update(grab=start, engine=initial_engine, y=initial_y,
                               after_grab_mask=0)
                if problem:
                    totals[problem] += 1
                    print(json.dumps({**details, "problem": problem}), file=sys.stderr)
                    continue
                totals[f"grab_engine_{initial_engine}"] += 1
                heights[initial_engine][initial_y] += 1
                durations[initial_engine][frame - start] += 1
                emit(case, before, trace)
                print(json.dumps({**details, "task2": frame}), file=sys.stderr)
            calibration()

    print(json.dumps({"type": "summary", "movie": label, "counts": dict(totals),
                      "heights": heights, "durations": durations}), file=sys.stderr)
    if totals["grab_engine_4"] < 100 or len(heights[4]) < 10:
        raise ValueError(f"{label}: insufficient ordinary grab coverage")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    parser.add_argument("happylee", type=Path)
    parser.add_argument("maru", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    try:
        with tempfile.TemporaryDirectory(prefix="smb-slide-samples-") as directory:
            path = Path(directory) / "game.nes"
            path.write_bytes(rom)
            for label, launch, grab, task2 in REFERENCES:
                movie = read_movie(getattr(args, label), rom)
                if len(movie) < task2 + 2 or any(left or right for left, right in movie[:2]):
                    raise ValueError(f"{label}: expected full movie with two leading neutral rows")
                measure(args.core, path, rom, movie[2:], label, launch, grab, task2)
    except ValueError as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
