"""Emit QuickNES states for the Lean opening acceleration test."""

import argparse
from pathlib import Path
import random
import sys
import tempfile

from replay import RAM_FIELDS, read_movie, read_rom, replay


def openings():
    # Cold boot with Start on row 40. No movie data used.
    boot = [(0, 0)] * 194
    boot[39] = (8, 0)
    # Both directions change facing without losing rightward motion.
    # Neutral then coasts below speed eleven without a skid reset.
    for run in (14, 16):
        yield f"coast-{run}", boot + [(129, 0)] * run + [(192, 0)] + [(0, 0)] * (31-run)
    for jump in range(1, 33):
        for first in (128, 192):
            pads = [(first, 0)] + [(129, 0)] * max(31, jump + 19)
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


def check_jump(rows, launch):
    speed = rows[launch - 1]["absolute"]
    initial, first, later = (
        (-1024, 32, 112) if speed < 16 else
        (-1024, 30, 96) if speed < 25 else (-1280, 40, 144)
    )
    y, v = 0, initial
    for k, row in enumerate(rows[launch:launch + 20]):
        new_y = (row["player_y"] - 176) * 256 + row["y_fraction"]
        new_v = ((row["vy"] + 128) % 256 - 128) * 256 + row["y_force"]
        if (new_y > y + v or new_v > v + (first if k == 0 else later)
                or new_y >= 0 or row["state"] == 0):
            raise ValueError((launch, k, speed, y, v, new_y, new_v))
        y, v = new_y, new_v
    return speed, y, v


def samples(core, rom, path, name, inputs):
    trace = list(replay(core, path, rom, inputs))
    if len(trace) != len(inputs):
        raise ValueError(f"short replay for {name}")
    rows = [dict(zip(RAM_FIELDS, values)) for values in trace[193:]]
    if name.startswith("tap"):
        launch = int(name[3:].split("-")[0])
        print(name, *check_jump(rows, launch), file=sys.stderr)
        rows = rows[:33]
    airborne = False
    for k, row in enumerate(rows):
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
    RAM_FIELDS.update(force=0x705, face=0x33, state=0x1D, absolute=0x700,
                      y_fraction=0x416, vy=0x9F, y_force=0x433)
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
