"""Probe the tick-198 entry conditions with controller-only QuickNES branches."""

import argparse
from collections import deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import tempfile

from hop_search import state_api
from replay import read_movie, read_rom, replay


START = 6582
ROOT = START+154


def project(r):
    x = 65536*r[0x6d]+256*r[0x86]+r[0x400]
    y = 256*(r[0xb5]-1)+r[0xce]
    v = 256*((r[0x9f]+128) % 256-128)+r[0x433]
    return x, y, v, r[0x67d], r[0x1d], r[14]


def sweep(core, path, rom, movie):
    state = state_api(core)
    pads = read_movie(movie, rom)[2:ROOT+2]
    pending = deque(pads)
    rows = []

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, ram):
        if frame >= ROOT:
            rows.append(project(ram))

    with closing(replay(core, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, ROOT):
            pass
        size = state.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if len(rows) != 1 or not size or not state.retro_serialize(saved, size):
            raise ValueError("snapshot")
        control = None
        for start, hold in [*product(range(155, 199), (1, 4, 8, 12, 16, 20, 24, 28, 32)), (155, 1)]:
            if not state.retro_unserialize(saved, size):
                raise ValueError("restore")
            rows.clear()
            pending.extend((129 + 256*int(start <= tick < start+hold), 0)
                           for tick in range(155, 200))
            for _ in range(45):
                next(frames)
            if len(rows) != 45 or pending:
                raise ValueError("short branch")
            if (start, hold) == (155, 1):
                if control is not None:
                    if control != rows:
                        raise ValueError("replay mismatch")
                    break
                control = rows.copy()
            x, y, v, coin, player, engine = rows[-2]
            # A jump can replace vertical velocity before integration.
            # Only compare directions where the next integer Y changes.
            after = rows[-1][1]
            near = 463*256 <= x <= 463*256+16
            ok = (73 <= y <= 176 and (y > 77 or after >= y)
                  and (y < 176 or after <= y) and (y < 160 or not coin))
            print(movie.name, start, hold, x, y, v, coin, player, engine, after, int(near), int(ok))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for movie in (args.happy, args.maru):
            sweep(args.core, path, rom, movie)


if __name__ == "__main__":
    main()
