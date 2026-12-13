"""Probe the eleven-move SecondClock window from HappyLee's 4-2 wall.

Change only the position fraction in RAM. The restored state and
controller stream are shared across fractions. A hit is a necessary
horizontal condition, not evidence of a valid release or completion.
"""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from pathlib import Path
import random
import sys
import tempfile

from check_drift_average import check, sample
from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay

ROOT = 6783
LENGTH = 32


def streams(pads):
    yield "control", pads[ROOT:ROOT+LENGTH]
    for pad in PADS:
        yield f"hold-{pad}", [(pad, 0)]*LENGTH
    for seed in range(420400, 420464):
        rng = random.Random(seed)
        yield f"seed-{seed}", [(rng.choice(PADS), 0) for _ in range(LENGTH)]


def run(core_path, path, rom, movie):
    core = state_api(core_path)
    pads = read_movie(movie, rom)[2:]
    pending = deque(pads[:ROOT])
    ram = None

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, view):
        nonlocal ram
        ram = view

    counts = Counter()
    print("fraction trial tick pad x speed facing timer gain step")
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in range(ROOT):
            next(frames)
        original = bytes(ram)
        if pending or sample(original) != (119920, 216, 1, 16):
            raise ValueError("expected HappyLee's impact on frame 6783")
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        pending.extend(pads[ROOT:ROOT+LENGTH])
        reference = []
        for _ in range(LENGTH):
            next(frames)
            reference.append(bytes(ram))
        for trial, inputs in streams(pads):
            for frac in range(16, 256, 16):
                if pending or not core.retro_unserialize(saved, size) or bytes(ram) != original:
                    raise ValueError("restore failed")
                ram[0x400] = frac
                states = [sample(ram)]
                pending.extend(inputs)
                valid = True
                for tick, pad in enumerate(inputs, 1):
                    next(frames)
                    if trial == "control" and frac == 112 and bytes(ram) != reference[tick-1]:
                        raise ValueError(("unmodified replay", tick))
                    before = states[-1]
                    after = sample(ram)
                    states.append(after)
                    verdict = check(before, after) if tick <= 11 else "-"
                    valid &= verdict in ("ok", "-")
                    print(frac, trial, tick, pad[0], *after, after[0]-before[0], verdict)
                counts["cases"] += 1
                counts["burst_steps"] += valid
                release = states[11][0]
                if 479*256+16 <= release < 480*256:
                    counts["in_window"] += 1
                    if states[11][1] <= 255 and states[13][1] <= 255:
                        counts["both_slow"] += 1
                        if states[26][0] - release <= 2544 and states[26][0] >= 489*256:
                            counts["lead"] += 1
    print(dict(counts), file=sys.stderr)
    if counts["cases"] != 1215 or counts["burst_steps"] != counts["cases"]:
        raise ValueError("incomplete sweep or drift assumption violated")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "movie"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        run(args.core, path, rom, args.movie)


if __name__ == "__main__":
    main()
