"""Differential checks for the interval clock under generated input."""

import argparse
import collections
import csv
from pathlib import Path
import random
import tempfile

from replay import RAM_FIELDS, read_movie, read_rom, replay


def sample_pads(seed, length):
    """Generate held button masks, including simultaneous direction presses."""
    rng = random.Random(seed)
    pads = []
    while len(pads) < length:
        # Bias towards no input and towards forward movement, while sampling
        # every physical button. Port 2 stays disconnected.
        mask = rng.choice([0, 1 << 7, rng.randrange(512)])
        pads.extend([(mask & ~2, 0)] * rng.randint(1, 12))
    return pads[:length]


def check(frames, model, reload, prefix):
    counts = collections.Counter()
    previous = None
    for frame, sample in enumerate(frames, start=1):
        now = dict(zip(RAM_FIELDS, sample))
        if previous is None:
            previous = now
            continue
        last, previous = previous, now
        if frame <= prefix:
            continue
        # Keep the experiment in World 1-1 normal engine mode. On these
        # rows the frame byte discriminates completed updates from stalling.
        local = all(
            (row["mode"], row["mode_task"], row["world"], row["level"]) == (1, 3, 0, 0)
            for row in (last, now)
        )
        if not local:
            continue
        phase = last["interval_timer"]
        if phase > reload:
            raise ValueError(f"row {frame}: invalid phase {phase} for reload {reload}")
        frame_advanced = now["game_frame"] == (last["game_frame"] + 1) % 256
        paused = bool(now["pause_status"] & 1)
        if frame_advanced and not paused:
            enabled = last["timer_control"] <= 1
            counts["clock" if enabled else "frozen"] += 1
            if enabled and phase == 0:
                counts["rollovers"] += 1
        elif paused and now["game_frame"] == last["game_frame"]:
            enabled = False
            counts["paused"] += 1
        else:
            counts["unclassified"] += 1
            continue
        expected, _ = model[(reload, int(enabled), phase, 0)]
        if now["interval_timer"] != expected:
            raise ValueError(
                f"row {frame}: clock {phase} -> {now['interval_timer']}, expected {expected}"
            )
        if last["star_flag_task"] == 4 and not now["event_music"]:
            count = last["enemy_interval_0"]
            _, expected_count = model[(reload, int(enabled), phase, count)]
            if now["enemy_interval_0"] != expected_count:
                raise ValueError(f"row {frame}: slot 0 timer did not match {expected_count}")
            counts["flag_timer"] += 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", required=True, type=Path)
    parser.add_argument("--rom", required=True, type=Path)
    parser.add_argument("--movie", required=True, type=Path)
    parser.add_argument("--model", required=True, type=Path)
    parser.add_argument("--region", choices=("PAL", "NTSC"), required=True)
    parser.add_argument("--model-reload", type=int, choices=(17, 20),
                        help="override the expected clock for a negative control")
    parser.add_argument("--input-skip", default=0, type=int)
    parser.add_argument("--movement-prefix", required=True, type=int,
                        help="keep this many emulator frames before generating movement inputs")
    parser.add_argument("--flag-prefix", required=True, type=int,
                        help="keep this many emulator frames before perturbing the flag sequence")
    args = parser.parse_args()
    rom = read_rom(args.rom)
    movie = read_movie(args.movie, rom, args.region)
    if not 0 <= args.input_skip < len(movie) or any(a or b for a, b in movie[:args.input_skip]):
        parser.error("input skip must cover only leading neutral rows")
    movie = movie[args.input_skip:]
    if not 0 <= args.movement_prefix < args.flag_prefix < len(movie):
        parser.error("prefixes must be ordered and within the movie")
    reload = args.model_reload if args.model_reload is not None else (
        17 if args.region == "PAL" else 20
    )
    with args.model.open(newline="") as file:
        model = {
            tuple(map(int, (r, enabled, phase, count))): (int(next_phase), int(next_count))
            for r, enabled, phase, count, next_phase, next_count in list(csv.reader(file))[1:]
        }
    total = collections.Counter()
    with tempfile.TemporaryDirectory(prefix="smb-clock-") as directory:
        rom_path = Path(directory) / "game.nes"
        rom_path.write_bytes(rom)
        for label, prefix, length in (
            ("movement", args.movement_prefix, 500),
            ("flag", args.flag_prefix, 220),
        ):
            for seed in range(12):
                schedule = movie[:prefix] + sample_pads(seed, length)
                try:
                    trace = replay(args.core, rom_path, rom, schedule, args.region)
                    counts = check(trace, model, reload, prefix)
                except ValueError as error:
                    parser.exit(1, f"{label} seed {seed}: {error}\n")
                print(label, seed, dict(sorted(counts.items())))
                total.update(counts)
    print("total", dict(sorted(total.items())))
    if not total["rollovers"] or not total["paused"] or not total["flag_timer"]:
        parser.exit(1, "missing rollover, pause or flag timer coverage\n")


if __name__ == "__main__":
    main()
