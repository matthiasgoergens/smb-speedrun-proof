# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare NTSC 4-2 camera and parser RAM to the forward clock on each frame."""

import argparse
from collections import deque
from contextlib import closing
import csv
import ctypes as c
import hashlib
from itertools import islice
from pathlib import Path
import random
import sys
import tempfile

from check_drop50 import ROOT
from hop_search import PADS, state_api
from prove_accel import PRG_DIGEST
from prove_wall_render import INPUTS, frames
from replay import read_movie, read_rom, replay


def cases(movie):
    yield -1, movie
    for seed in range(128):
        rng = random.Random(seed)
        if seed < 16:
            # No movie controls from the start of the underground room.
            jump = rng.randrange(90, 185)
            yield seed, [(PADS[10 | (jump <= i < jump+20)] if rng.randrange(10)
                          else rng.choice(PADS), 0) for i in range(len(movie))]
        elif seed < 32:
            # Perturb the approach with short arbitrary bursts, then run right.
            start = rng.randrange(160, 193)
            burst = [(rng.choice(PADS), 0) for _ in range(rng.randrange(1, 17))]
            yield seed, movie[:start] + burst + [(PADS[10], 0)]*(len(movie)-start-len(burst))
        elif seed < 64:
            jump = 100 + 2*(seed-32)
            yield seed, [(PADS[11 if jump <= i < jump+24 else 10], 0)
                         for i in range(len(movie))]
        elif seed < 96:
            # Earlier jumps to cross the first gap, then jump towards the wall.
            first = 54 + (seed-64)
            yield seed, [(PADS[11 if first <= i < first+24 or 144 <= i < 168 else 10], 0)
                         for i in range(len(movie))]
        else:
            first, second = 68 + (seed-96)//4, 126 + seed%4
            yield seed, [(PADS[11 if first <= i < first+24 or second <= i < second+12
                               or 183 <= i < 207 else 10], 0) for i in range(len(movie))]


def check(data, pads, seed, reference, output):
    previous = (0, 24, 0)
    seen = reached = False
    cost = excess = 0
    for i, m in enumerate(data):
        x = 256*m[0x6d]+m[0x86]
        s = 256*m[0x71a]+m[0x71c]
        r, col, t = m[0x73d], 16*m[0x725]+m[0x726], m[0x71f]
        cells = m[0x61d:0x67e:16]
        edge, old, task = previous
        delta = s - edge
        if i == 50 and not s <= x <= 96:
            raise ValueError(("opening camera", seed, s, x))
        if 50 < i <= 217:
            excess += max(0, delta-3)
            if excess > 10 or s >= 608:
                raise ValueError(("camera through release", seed, i, s, excess))
        if task != t:
            cost += max(0, delta-4)
        elif t or r >= 32:
            cost += delta
        row = (seed, i, pads[i-1][0] if i else -1, m[14], x, 256*m[0xb5]+m[0xce], s, r, col, t, cost, *cells)
        output.writerow(row)
        if r + 4*t > 31 + cost or cost > 79:
            raise ValueError(("service", row))
        tick = (old + (task in (1, 5)), (task-1) % 8)
        if (s < edge or s >= 608 or t >= 8 or m[0x6a0] != col % 32
                or (col, t) not in ((old, task), tick)
                or r + 16*col + 16*((t+3)//4) != s+384):
            raise ValueError(("parser clock", previous, row))
        if t in (3, 7) and t != task and col <= 29:
            # The object task draws now. The column increment runs later.
            cursor, tiles = reference[col+1]
            actual = [m[p] for p in INPUTS]
            expected = [col % 32 if p == 0x6a0 else col // 16 if p == 0x725 else
                        col % 16 if p == 0x726 else v for p, v in zip(INPUTS, cursor, strict=True)]
            base = 0x5d0+col%16
            if actual != expected or list(m[base:base+208:16]) != tiles:
                raise ValueError(("draw", row, actual, expected, list(m[base:base+208:16]), tiles))
            seen |= col == 29
        if not seen and any(cells):
            raise ValueError(("nonempty before first draw", row))
        if seen and (any(cells[:6]) or cells[6] not in (0, 194)):
            raise ValueError(("cells", row))
        if 462 <= x < 474:
            reached |= m[0xb5] == 1 and 72 <= m[0xce] <= 176
            if not seen or not 96+r < s <= x or x-s > 255 or r > 110:
                raise ValueError(("wall window", row))
        previous = s, col, t
    return seen, reached


def run(core_path, rom, path, movie):
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    reference = list(frames(rom[16:32784], bytes(2048)))
    inputs = read_movie(movie, rom)[2:2+ROOT+240]
    if len(inputs) != ROOT+240:
        raise ValueError("short movie")
    pending = deque(inputs[:ROOT])
    core = state_api(core_path)
    data = []
    ram = None

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, view):
        nonlocal ram
        ram = view
        if frame >= ROOT:
            data.append(bytes(view))

    output = csv.writer(sys.stdout)
    output.writerow("seed tick pad engine x y edge remainder column task cost y4 y5 y6 y7 y8 y9 y10".split())
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as samples:
        for _ in islice(samples, ROOT):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("cannot save 4-2")
        initial = data[-1]
        if (initial[0x75f], initial[0x75c], initial[0x86], initial[0x6a0]) != (3, 1, 40, 24):
            raise ValueError("unexpected opening")
        for seed, pads in cases(inputs[ROOT:]):
            if not core.retro_unserialize(saved, size) or bytes(ram) != initial:
                raise ValueError("cannot restore 4-2")
            data[:] = [initial]
            pending.extend(pads)
            for _ in pads:
                next(samples)
            if len(data) != 241:
                raise ValueError("missing frames")
            seen, reached = check(data, pads, seed, reference, output)
            print(seed, seen, reached, file=sys.stderr)
            if seed in (-1, 16, 96) and not reached:
                raise ValueError("control missed wall")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/"game.nes"
        path.write_bytes(rom)
        run(args.core, rom, path, args.maru)


if __name__ == "__main__":
    main()
