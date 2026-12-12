"""Extract NTSC world loads and controlled intervals, using QuickNES post-frames."""

import argparse
import hashlib
from pathlib import Path
import tempfile

from prove_accel import PRG_DIGEST
from replay import RAM_FIELDS, read_movie, read_rom, replay


def splits(rows):
    last = None
    for frame, row in enumerate(rows, 1):
        ram = dict(zip(RAM_FIELDS, row, strict=True))
        mode = ram["mode"]
        if mode == 2:
            yield frame, "axe", ram
            return
        if mode != 1:
            continue
        task, engine = ram["mode_task"], ram["engine_subroutine"]
        state = task, engine, ram["world"], ram["level"], ram["area"]
        if state != last:
            if task == 0:
                yield frame, "load", ram
            elif task == 3 and engine in (2, 3, 4, 5, 8):
                yield frame, {2: "side", 3: "down", 4: "slide", 5: "walk", 8: "play"}[engine], ram
        last = state
    raise ValueError("no axe contact")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    parser.add_argument("movies", nargs="+", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        raise ValueError("expected World NTSC PRG")
    print("movie frame event world level area phase x y")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for movie in args.movies:
            pads = read_movie(movie, rom)
            if pads[:2] != [(0, 0)] * 2:
                raise ValueError("expected two initial neutral rows")
            events = list(splits(replay(args.core, path, rom, pads[2:] + [(0, 0)] * 180)))
            worlds = {}
            for frame, event, r in events:
                w = r["world"] + 1
                if event == "load":
                    worlds.setdefault(w, frame)
                print(movie.name, frame, event, w, r["level"] + 1, r["area"],
                      r["interval_timer"], 256 * r["player_page"] + r["player_x"], r["player_y"])
            if list(worlds) != [1, 4, 8]:
                raise ValueError(("unexpected world sequence", worlds))
            axe = events[-1][0]
            costs = (worlds[4], worlds[8] - worlds[4], axe - worlds[8])
            if any(n < bound for n, bound in zip(costs, (3132, 2582, 8938), strict=True)):
                raise ValueError(("relaxed cost exceeded replay", costs))
            if hashlib.sha256(movie.read_bytes()).hexdigest() == (
                "66f28af696f95f642ae962829d51a4d7071ee3255cf39b277c84c6f3ff6e191b"
            ) and costs != (3812, 3957, 10096):
                raise ValueError(("reference split changed", costs))


if __name__ == "__main__":
    main()
