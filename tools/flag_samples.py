"""Check post-warp dashes from two movies and randomise their openings."""

import argparse
from pathlib import Path
import random
import tempfile

from replay import RAM_FIELDS, read_movie, read_rom, replay


# First control frame, HappyLee and Maru grab frames, relaxed probe target.
STAGES = ((3979, 5422, 5425, 3584), (7931, 10342, 10343, 6000),
          (10977, 12473, 12473, 3440), (13120, 14487, 14513, 3408))


def sample(label, rows, start, target):
    air = False
    for k, row in enumerate(rows):
        r = dict(zip(RAM_FIELDS, row, strict=True))
        x = 65536 * r["player_page"] + 256 * r["player_x"] + r["x_fraction"]
        v = ((r["x_speed"] + 128) % 256 - 128) * 256 + r["force"]
        jumping = air or r["state"] != 0
        air = r["state"] != 0
        kind = "right" if r["face"] == 1 else "jump" if jumping else "other"
        if k == 0 and (r["engine_subroutine"], r["interval_timer"]) != (8, 1):
            raise ValueError(("unexpected control", start, r))
        if target and k == len(rows) - 1:
            if r["engine_subroutine"] not in (4, 5) or x < 256 * target:
                raise ValueError(("missing grab", start + k, r))
            # Only the threshold matters on the contact frame, not the
            # animation's forced horizontal snap.
            x = 256 * target
        print(label, k, x, v, kind)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happylee", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    RAM_FIELDS.update(force=0x705, face=0x33, state=0x1D)
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for i, movie in enumerate((args.happylee, args.maru)):
            pads = read_movie(movie, rom)[2:]
            trace = list(replay(args.core, path, rom, pads[:14513]))
            for start, happy, maru, target in STAGES:
                end = (happy, maru)[i]
                sample(f"movie{i}-{start}", trace[start-1:end], start, target)
            for start, *_ in STAGES[:2]:
                for seed in range(i*32, i*32+32):
                    rng = random.Random(seed + start)
                    suffix = [(rng.randrange(512) & ~12, 0) for _ in range(32)]
                    rows = list(replay(args.core, path, rom, pads[:start] + suffix))
                    sample(f"seed{seed}-{start}", rows[start-1:], start, None)


if __name__ == "__main__":
    main()
