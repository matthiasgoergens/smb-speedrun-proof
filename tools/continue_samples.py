"""Paired QuickNES tests for the NTSC world histories.

Use plain Start versus A+Start 55 frames after the first return to the
title. Compare one and two players on World 4 and two players with
generated controls only. Stop at first control after restart, fail at 12,000
frames. Any unexpected world-byte change invalidates the projection.
The paired runs share their pre-restart histories.
"""

import argparse
import hashlib
from pathlib import Path
import tempfile

from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


class Arrivals:
    """Observe first control of each loaded world opening in these schedules."""

    def __init__(self, label):
        self.label = label
        self.pending = True
        self.seen = []

    def sample(self, f, r):
        if r[0x770] != 1 or r[0x772] != 3:
            self.pending = True
        elif self.pending and r[0xe] == 8:
            self.pending = False
            # The bonus entry and exit in 1-1 also return control.
            # Keep the opening spawn or the selected halfway point.
            if r[0x75c] == 0 and r[0x6d] == r[0x75b] and r[0x86] == 40:
                world = r[0x75f] + 1
                print("control", self.label, f, r[0x753], world)
                self.seen.append((f, world))
                if f < {1: 194, 4: 3979, 8: 7931}[world]:
                    raise ValueError(("early arrival", self.label, f, world))
                return True
        return False


def check_run(core, path, rom, movie, two, resume):
    label = f"{'warp' if movie else 'generated'}-{1+two}p-{'resume' if resume else 'start'}"
    arrivals = Arrivals(label)
    restart = None
    last = None
    swapped = 0
    warp = False
    complete = False

    def inputs():
        for f in range(1, 12001):
            if complete:
                return
            if restart is not None:
                yield (264 if resume else 8, 0) if f == restart else (0, 0)
            elif f == 32 and two:
                yield 4, 0
            elif f == 34:
                yield 8, 0
            elif f <= 194:
                yield 0, 0
            elif movie and f <= 3812:
                yield movie[f-1]
            else:
                yield 129, 129  # Both players hold Right and B.

    def sample(f, r):
        nonlocal last, swapped, warp, restart, complete
        if f < 3:
            return
        row = tuple(r[i] for i in (0x770, 0x753, 0x75f, 0x766, 0x7fd))
        mode, player, active, other, saved = row
        if r[0x7fc] != 0:
            raise ValueError((label, f, "world selection unlocked", r[0x7fc]))
        if arrivals.sample(f, r) and restart is not None and f > restart:
            complete = True
        if last == row:
            return
        print(label, f, *row)
        if last is None:
            expected = (0, 0, 0)
        else:
            prev, old_player, a, b, c = last
            expected = (a, b, c)
            if restart is not None and f == restart:
                value = c if resume else 0
                expected = (value, value, c)
                if mode != 1:
                    raise ValueError(("failed restart", label, f))
            elif prev == 3 and mode == 0:
                restart = f + 55
                expected = (a, b, a)
            elif mode == 0 and restart is not None:
                expected = (0, 0, c)
            elif player != old_player:
                if not two or mode != 1:
                    raise ValueError((label, f, "unexpected swap", last, row))
                swapped += 1
                expected = (b, a, c)
            elif movie and not warp and active == 3:
                expected = (3, b, c)
                warp = True
        if (active, other, saved) != expected:
            raise ValueError((label, f, last, row, expected))
        last = row

    for _ in replay(core, path, rom, inputs(), after_frame=sample):
        pass
    if not complete or bool(movie) != warp or bool(swapped) != two:
        raise ValueError((label, restart, warp, swapped, last))
    if arrivals.seen[0] != (194, 1) or (movie and arrivals.seen[1] != (3979, 4)):
        raise ValueError(("missing arrival", label, arrivals.seen))
    return restart, swapped, last[2:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    movie = read_movie(args.happy, rom)[2:]
    print("schedule frame mode player active other saved")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        baseline = Arrivals("reference")
        for _ in replay(args.core, path, rom, movie, after_frame=baseline.sample):
            pass
        if baseline.seen != [(194, 1), (3979, 4), (7931, 8)]:
            raise ValueError(("reference cuts", baseline.seen))
        for prefix, two in ((movie, False), (movie, True), (None, True)):
            start, resume = (check_run(args.core, path, rom, prefix, two, a) for a in (False, True))
            saved = 3 if prefix and not two else 0
            if (start[:2] != resume[:2] or start[2] != (0, 0, saved)
                    or resume[2] != (saved, saved, saved)):
                raise ValueError(("paired restart", start, resume))


if __name__ == "__main__":
    main()
