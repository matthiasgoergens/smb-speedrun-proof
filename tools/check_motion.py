"""Measure horizontal displacement on generated World 1-1 surface movement."""

import argparse
import collections
from pathlib import Path
import tempfile

from check_clock import sample_pads
from replay import RAM_FIELDS, read_movie, read_rom, replay


def position(row):
    return 65536 * row["player_page"] + 256 * row["player_x"] + row["x_fraction"]


def playing(row):
    return tuple(row[k] for k in ("mode", "mode_task", "engine_subroutine", "world", "level")) == (
        1, 3, 8, 0, 0
    )


def check(trace, prefix, delta):
    stats = collections.Counter()
    previous = None
    maximum = 0
    anomalies = []
    for tick, sample in enumerate(trace, 1):
        row = dict(zip(RAM_FIELDS, sample))
        last, previous = previous, row
        if tick <= prefix or last is None or not (playing(last) and playing(row)):
            continue
        delta_x = position(row) - position(last)
        # Unwrap the 16-bit pixel coordinate before comparing the observed net step.
        delta_x = (delta_x + 2**23) % 2**24 - 2**23
        maximum = max(maximum, delta_x)
        if delta_x > 640:
            anomalies.append((tick, position(last), position(row), row["x_speed"]))
        active = row["game_frame"] == (last["game_frame"] + 1) % 256
        stats["control"] += 1
        if active and row["collision_bits"] & 3 == 3 and last["collision_bits"] & 3 == 3:
            stats["integrator_scope"] += 1
            stats["integrator_match"] += delta_x == delta[row["x_speed"]]
        if row["collision_bits"] & 3 != 3:
            stats["side_collision"] += 1
    return stats, maximum, anomalies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", required=True, type=Path)
    parser.add_argument("--rom", required=True, type=Path)
    parser.add_argument("--movie", required=True, type=Path)
    parser.add_argument("--model", required=True, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    movie = read_movie(args.movie, rom)[2:]
    delta = dict(tuple(map(int, line.split(","))) for line in args.model.read_text().splitlines())
    total = collections.Counter()
    overall_maximum = 0
    with tempfile.TemporaryDirectory(prefix="smb-motion-") as directory:
        rom_path = Path(directory) / "game.nes"
        rom_path.write_bytes(rom)
        # First root is the opening flat ground. Second keeps the reference
        # until before the pipe, then masks Down to stay on the surface.
        for prefix in (194, 515):
            for seed in range(12, 24):
                pads = [(p1 & ~(1 << 5), p2) for p1, p2 in sample_pads(seed, 600)]
                trace = replay(args.core, rom_path, rom, movie[:prefix] + pads)
                stats, maximum, anomalies = check(trace, prefix, delta)
                print(prefix, seed, maximum, dict(sorted(stats.items())), anomalies)
                total.update(stats)
                overall_maximum = max(overall_maximum, maximum)
    print("max", overall_maximum, "total", dict(sorted(total.items())))


if __name__ == "__main__":
    main()
