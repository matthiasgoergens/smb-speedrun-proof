"""Compare the Lean bonus projection to power-on QuickNES branches."""

import argparse
from collections import Counter
from pathlib import Path
import sys
import tempfile

from replay import RAM_FIELDS, read_movie, read_rom, replay


def read_model(path):
    wall, run, air = {}, {}, {}
    for line in path.read_text().splitlines():
        tag, *args = line.split()
        if tag == "wall":
            wall[int(args[0])] = int(args[1])
        elif tag == "run":
            k, x, v, kind = args
            run[int(k)] = int(x), int(v), kind.split(".")[-1]
        elif tag == "air":
            hold, k, y, v, cross = map(int, args)
            air[hold, k] = y, v, cross
        else:
            raise ValueError(line)
    if set(wall) != set(range(45, 52)) or set(run) != set(range(51, 100)):
        raise ValueError("incomplete horizontal witness")
    return wall, run, air


def packed(speed, fraction):
    return ((speed + 128) % 256 - 128) * 256 + fraction


def observe(core, rom, path, movie, root, label, hold, mask, model):
    wall, run, air = model
    cross = air[hold, 1][2]
    pads = movie[:root + 111] if mask is None else movie[:root + 78] + [
        (mask | (256 if k < hold else 0), 0) for k in range(cross + 12)
    ]
    rows = [dict(zip(RAM_FIELDS, row)) for row in replay(core, path, rom, pads)][root-1:]
    if len(rows) != len(pads) - root + 1:
        raise ValueError("short replay")
    if (rows[78]["state"], rows[78]["player_y"], rows[78]["absolute"]) != (0, 128, 40):
        raise ValueError(f"unexpected launch state for {label}")
    crossing_x = None
    for i in range(45, len(rows)):
        r = rows[i]
        x = (256 * r["player_page"] + r["player_x"]) * 256 + r["x_fraction"]
        y = r["player_y"] * 256 + r["yf"]
        vy = packed(r["vy"], r["fy"])
        vx = packed(r["x_speed"], r["fx"])
        airborne = rows[i-1]["state"] != 0 or r["state"] != 0
        kind = "right" if r["face"] == 1 else "jump" if airborne else "other"
        k = i - 78
        if mask is None and i <= 99:
            if i <= 51 and x != wall[i]:
                raise ValueError((label, i, x, wall[i]))
            if i >= 51:
                px, pv, pk = run[i]
                if x != px or (i <= 61 and (vx, kind) != (pv, pk)):
                    raise ValueError((label, i, x, vx, kind, run[i]))
        if k < 1:
            continue
        py, pv, _ = air[hold, k]
        if k == cross:
            crossing_x = x
        landed = r["state"] == 0
        print(label, hold, mask, k, x, y, vy, py, pv, cross, r["state"], r["engine_subroutine"])
        if landed:
            # LandPlyr clears velocity and the low pixel nibble, retaining the fraction.
            if (y, vy) != (py & ~0xF00, 0):
                raise ValueError((label, hold, mask, k, "landing", y, vy, py))
            if r["player_y"] == 176 and (
                k != cross + 12 or crossing_x is None or crossing_x < 173 * 256
            ):
                raise ValueError((label, hold, mask, k, "lower floor", crossing_x))
            if mask is None and (k, r["player_y"], r["engine_subroutine"]) != (33, 176, 2):
                raise ValueError("reference missed side entry")
            return k, r["player_y"]
        if (y, vy) != (py, pv):
            raise ValueError((label, hold, mask, k, y, vy, py, pv))
    raise ValueError((label, hold, mask, "no landing"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("core", "rom", "movie", "model"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    RAM_FIELDS.update(state=0x1D, absolute=0x700, face=0x33, fx=0x705,
                      yf=0x416, vy=0x9F, fy=0x433)
    model = read_model(args.model)
    rom = read_rom(args.rom)
    movie = read_movie(args.movie, rom)[2:]
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        observe(args.core, rom, path, movie, 653, "reference", 1, None, model)
        for mask in (0, 64, 129):
            outcomes = Counter()
            for hold in range(1, 33):
                k, y = observe(args.core, rom, path, movie, 653, "fork", hold, mask, model)
                outcomes[y, k - model[2][hold, 1][2]] += 1
            print(mask, dict(outcomes), file=sys.stderr)


if __name__ == "__main__":
    main()
