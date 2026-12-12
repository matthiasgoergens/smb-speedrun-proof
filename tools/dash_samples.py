"""Emit QuickNES states for the Lean opening acceleration test."""

import argparse
from pathlib import Path
import random
import tempfile

from replay import RAM_FIELDS, read_movie, read_rom, replay


def openings():
    # Cold boot with Start on row 40. No movie data used.
    boot = [(0, 0)] * 194
    boot[39] = (8, 0)
    for jump in range(1, 33):
        for first in (128, 192):
            pads = [(first, 0)] + [(129, 0)] * 31
            pads[jump - 1] = (pads[jump - 1][0] | 256, 0)
            yield f"tap{jump}-{first}", boot + pads
    for seed in range(512):
        rng = random.Random(seed)
        pads = []
        while len(pads) < 32:
            # Exclude Start so an input row is one movement call.
            buttons = rng.choice([128, 129, 192, 193, rng.randrange(512) & ~8])
            pads.extend([(buttons, 0)] * rng.randint(1, 5))
        yield f"seed{seed}", boot + pads[:32]


def samples(core, rom, path, name, inputs):
    trace = list(replay(core, path, rom, inputs))
    if len(trace) != len(inputs):
        raise ValueError(f"short replay for {name}")
    airborne = False
    for k, values in enumerate(trace[193:]):
        row = dict(zip(RAM_FIELDS, values))
        x = row["player_page"] * 65536 + row["player_x"] * 256 + row["x_fraction"]
        v = ((row["x_speed"] + 128) % 256 - 128) * 256 + row["force"]
        # The landing call uses airborne physics before the collision sets state 0.
        air_call = airborne or row["state"] != 0
        airborne = row["state"] != 0
        kind = "right" if row["face"] == 1 else "jump" if air_call else "other"
        print(name, k, x, v, kind)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    RAM_FIELDS.update(force=0x705, face=0x33, state=0x1D)
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        movie = read_movie(args.movie, rom)[2:]
        samples(args.core, rom, path, "reference", movie[:562])
        for name, inputs in openings():
            samples(args.core, rom, path, name, inputs)


if __name__ == "__main__":
    main()
