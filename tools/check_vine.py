"""Replay the 4-2 vine route and check both Lean projections from power-on."""

import argparse
import hashlib
import subprocess
from pathlib import Path
import tempfile
from typing import NamedTuple

from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


CONTROL = 6582
HIT = 455
GRAB = 696
ROOF = 7245


class State(NamedTuple):
    x: int
    y: int
    phase: int
    height: int
    engine: int
    task: int
    world: int
    tiles: tuple


def project(r):
    x = (256*r[109] + r[134])*256 + r[1024]
    y = (256*(r[181]-1) + r[206])*256 + r[0x416]
    return State(x, y, r[9] % 4, r[0x399], r[14], r[0x772], r[0x75f]+1,
                 tuple(r[0x500+16*i] for i in range(3)))


def schedule(pads, rows, wait):
    yield from pads[:CONTROL+HIT]
    # Reveal the hidden steps below the vine, jump back up and grab it.
    for end, mask in [(521, 65), (522, 321), (536, 385), (560, 129),
                      (568, 385), (592, 65), (628, 321), (629, 65),
                      (646, 321), (650, 129), (662, 321), (GRAB, 385)]:
        while len(rows) <= end:
            yield mask, 0
    for _ in range(wait):
        yield 0, 0
    while len(rows) <= 1200:
        if rows[-1].task == 3 and rows[-1].engine == 8 and rows[-1].x < 80*256:
            break
        yield 16, 0
    else:
        raise ValueError(("no vine exit", wait))
    # Synchronise with the movie's first platform jump. Keep B+Right at
    # tick 153 to avoid losing speed before jumping up onto the roof.
    for tick in range(11, 477):
        yield (129, 0) if tick < 65 or tick == 153 else pads[ROOF+tick-1]


def check(rows):
    def first(start, test):
        return next(i for i in range(start, len(rows)) if test(rows[i]))

    def growth(start, stop):
        if rows[start].height > 1:
            raise ValueError(("initial height", start))
        for i in range(start+1, stop+1):
            a, b = rows[i-1], rows[i]
            if b.phase != (a.phase+1)%4 or b.height-a.height != int(b.phase >= 2):
                raise ValueError(("growth", i, a, b))

    def ascent(start, stop):
        for i in range(start+1, stop+1):
            if rows[i-1].y - rows[i].y != 224:
                raise ValueError(("climb", i, rows[i-1], rows[i]))

    def travel(a, b, pixels):
        if 640*(b-a) < 256*pixels:
            raise ValueError(("travel", a, b, pixels))

    if rows[0].x > 40*256 or rows[HIT].x//256 + 8 < 1024:
        raise ValueError("approach")
    for i in range(50):
        v = 152+152*min(i+1, 34)+456*max(0, i-33)
        if rows[i+1].x-rows[i].x > min(640, 16*(v//256)):
            raise ValueError(("opening", i))
    if rows[HIT].x-rows[50].x > 640*(HIT-50):
        raise ValueError("post-fall displacement")
    travel(0, HIT, rows[HIT].x//256-40)
    auto = first(GRAB, lambda s: s.engine == 1)
    y = rows[auto].y//256
    if not 8 <= y < 32:
        raise ValueError(("side contact", y))
    row = (y+24)//16
    write = first(HIT, lambda s: s.tiles[row-2] == 0x26)
    if write >= auto or (96-rows[write].height)//16 != row or rows[write].height < 32:
        raise ValueError(("tile", write, rows[write]))
    growth(HIT, write)
    high = first(auto, lambda s: s.y//256 <= -29)
    ascent(auto, high)
    spawn = first(high, lambda s: s.task == 3 and s.engine == 7)
    if spawn-high < 24 or rows[spawn].y//256 != 240:
        raise ValueError(("load", high, spawn))
    grown = first(spawn, lambda s: s.height == 96)
    growth(spawn, grown)
    if any(s.y//256 != 240 or s.engine != 7 for s in rows[spawn:grown+1]):
        raise ValueError("moved before growth")
    top = first(grown, lambda s: s.y//256 <= 152)
    ascent(grown, top)
    free = first(top, lambda s: s.engine == 8)
    peak = max(range(free, len(rows)), key=lambda i: rows[i].x)
    start, apex, pipe = (rows[i].x//256 for i in (free, peak, -1))
    end = len(rows)-1
    if (rows[end].engine, rows[end].world) != (3, 8) or not 804 <= pipe < 813:
        raise ValueError(("pipe", end, rows[end]))
    if start > 80 or apex < 957:
        raise ValueError(("roof", start, apex))
    travel(free, peak, apex-start)
    travel(peak, end, apex-pipe)
    travel(free, end, pipe-start)
    if end < 1148:
        raise ValueError("contradiction to Vine.lower")
    return write, auto, y, high, spawn, grown, top, free, start, peak, apex, end, pipe


def prove(rom, directory):
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    source = directory / "VineCode.lean"
    source.write_text(Path(__file__).with_name("vine.lean.in").read_text().format(
        growth=list(prg[0x395b:0x396a]), entry=list(prg[0x30ac:0x30b3]),
        tile=list(prg[0x3999:0x39a0]), climb=list(prg[0x33cf:0x33ec])))
    result = subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean", str(source)],
                            text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="")
    result.check_returncode()
    for name in ("growthCode", "entryCode", "tileCode", "climbCode"):
        if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in result.stdout:
            raise ValueError(("missing proof", name))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    pads = read_movie(args.happy, rom)[2:]
    with tempfile.TemporaryDirectory() as directory:
        prove(rom, Path(directory))
        print("wait write auto y high spawn grown top free startX peak peakX entry pipeX")
        path = Path(directory)/"game.nes"
        path.write_bytes(rom)
        for wait in range(16):
            rows = []

            def capture(frame, ram):
                if frame >= CONTROL:
                    rows.append(project(ram))

            for _ in replay(args.core, path, rom, schedule(pads, rows, wait), after_frame=capture):
                pass
            print(wait, *check(rows))


if __name__ == "__main__":
    main()
