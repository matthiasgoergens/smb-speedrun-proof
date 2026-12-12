"""Probe the NTSC 1-1 castle sequence with synthetic post-grab RAM states."""

import argparse
import itertools
from pathlib import Path
import tempfile

from replay import RAM_FIELDS, read_movie, read_rom, replay


def measure(core, path, rom, inputs, grab, changes):
    def inject(frame, ram):
        if frame == grab:
            if (ram[14], ram[0x1D], ram[0xCE], ram[0x789]) != (5, 3, 164, 24):
                raise ValueError("expected the immediate flagpole glitch grab")
            for address, value in changes.items():
                ram[address] = value

    velocities = []
    for frame, sample in enumerate(replay(core, path, rom, inputs[:grab + 135],
                                          after_frame=inject), 1):
        if frame <= grab:
            continue
        row = dict(zip(RAM_FIELDS, sample))
        if row["star_flag_task"] != 0:
            return frame - grab, *velocities
        if 49 <= frame - grab <= 52:
            velocities.append(256 * row["x_speed"] + row["force"])
    raise ValueError("no castle entry")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--grab", type=int, default=1286)
    args = parser.parse_args()
    RAM_FIELDS.update(force=0x705)
    rom = read_rom(args.rom)
    inputs = read_movie(args.movie, rom)[2:]
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        def run(changes):
            return measure(args.core, path, rom, inputs, args.grab, changes)

        if run({}) != (126, 208, 416, 624, 776):
            raise ValueError("reference calibration failed")
        for direction, speed, running, fraction in itertools.product(
                (0, 1, 2, 3), (0, 11, 28, 33), (0, 40), range(0, 256, 16)):
            observed = run({0x45: direction, 0x700: speed, 0x703: running, 0x400: fraction})
            print(direction, speed, running, fraction, *observed, flush=True)


if __name__ == "__main__":
    main()
