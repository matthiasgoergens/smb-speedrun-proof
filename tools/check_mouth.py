"""Exercise all three warp mouths on one QuickNES landing frame."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import sys
import tempfile

from check_turn import CONTROL
from hop_search import state_api
from replay import read_movie, read_rom, replay


def test(core_path, rom, path, movie):
    core = state_api(core_path)
    frame = CONTROL + 1279
    inputs = deque(read_movie(movie, rom)[2:frame+2])
    ram = None

    def capture(_, r):
        nonlocal ram
        ram = r

    def pads():
        while inputs:
            yield inputs.popleft()

    counts = Counter()
    failures = []
    with closing(replay(core_path, path, rom, pads(), after_frame=capture)) as frames:
        for _ in islice(frames, frame):
            pass
        root = bytes(ram)
        if (256*root[109]+root[134], root[206], root[0x6d6]) != (2863, 126, 4):
            raise ValueError("expected HappyLee immediately before the 1-2 warp")
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        row = 0x5d0 + 8*16
        for shift, small, down, pixel in product((0, 2), (0, 1), (0, 32), range(2820, 3041)):
            if not core.retro_unserialize(saved, size) or bytes(ram) != root:
                raise ValueError("restore failed")
            # Preserve the subpixel, acceleration, Y and timing of the landing.
            # The original -40 speed byte crosses three integer pixels.
            ram[109], ram[134] = divmod(pixel+3, 256)
            ram[0x754] = small
            if shift:
                ram[row+2], ram[row+3] = 0, 0
                ram[row+4], ram[row+5] = 16, 17
            inputs.append((down, 0))
            next(frames)
            actual = (ram[14], ram[0x75f])
            world = next((3-i for i, start in enumerate((2852+16*shift, 2916, 2980))
                          if down and start <= pixel <= start+8), 0)
            observed = 256*ram[109]+ram[134]
            expected = (3 if world else 8, world)
            record = (shift, small, down, pixel, observed, ram[206], *expected, *actual)
            print(*record)
            counts[shift, *actual] += 1
            if expected != actual or (world and observed != pixel):
                failures.append(record)
    print(counts, file=sys.stderr)
    if failures:
        raise ValueError((len(failures), failures[:8]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        test(args.core, rom, path, args.happy)


if __name__ == "__main__":
    main()
