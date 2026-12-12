"""Check NTSC forced entrances from common power-on movie prefixes.

Compare both pipe intros on the reference, neutral, all non-Start,
four independent seed schedules per intro and a 64-frame pause at
offset 200. Keep every post-frame observation. One early control or
one changed movement or timer state challenges the projection. Each
schedule is a paired perturbation of the same prefix, not independent
evidence of the frequency of deviations in general play.
"""

import argparse
from pathlib import Path
import random
import tempfile

from replay import BUTTON_IDS, read_movie, read_rom, replay

# Power-on frame of the area request, total frames to control.
CARDS = ((3812, 167), (7769, 162), (10811, 166), (12954, 166), (15055, 166))
PIPES = (1942, 6040)
ALL = sum(1 << i for i in BUTTON_IDS if i != 3)


def variations(start):
    yield "neutral", [(0, 0)]*542
    yield "all", [(ALL, ALL)]*542
    for seed in range(4):
        rng = random.Random(start*10+seed)
        yield f"random-{seed}", [(rng.randrange(512) & ALL, rng.randrange(512) & ALL)
                                 for _ in range(542)]
    pause = [(0, 0)]*606
    pause[200] = pause[264] = (8, 0)
    yield "pause", pause


def collect(core, path, rom, pads):
    rows = [None]
    for _ in replay(core, path, rom, pads, after_frame=lambda _, r: rows.append(bytes(r))):
        pass
    if len(rows) != len(pads)+1:
        raise ValueError("truncated replay")
    return rows


def emit(rows, start, duration, label):
    delay = 64 if label == "pause" else 0
    for i in range(duration+delay+1):
        r = rows[start+i]
        offset = i - min(delay, max(0, i-200))
        active = (r[0x770], r[0x772], r[14]) == (1, 3, 8)
        paused = bool(r[0x776] & 1)
        if active != (offset == duration) or paused != (200 < i <= 200+delay):
            raise ValueError((label, start, i, active, paused))
        if duration == 542 and 165 <= offset < 499:
            if bytes(r[0x5a2:0x5ab]) != bytes(8) + bytes([0x1f]):
                raise ValueError(("pipe row", label, start, i, r[0x5a2:0x5ab]))
            expected = (0, 7, 0 if offset < 318 else 32, 176, 0)
            if tuple(r[k] for k in (0x752, 0x710, 0x3c4, 0xce, 0x71a)) != expected:
                raise ValueError(("automatic walk", label, start, i))
        if duration == 542 and 525 <= offset < 542 and (r[0x752], r[0x710]) != (0, 1):
            raise ValueError(("fall", label, start, i))
        print(label, start, duration, i, offset, r[0x772], r[0x73c], r[0x71e],
              r[14], r[0x77f], r[0x7a0], r[0x6de],
              (256*r[0x6d]+r[0x86])*256+r[0x400], r[0xce]*256+r[0x416],
              r[0x57], r[0x705], r[0x45], r[0x9f]*256+r[0x433], r[0x700],
              r[0x701]*256+r[0x702], r[0x456], r[0x1d])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    pads = read_movie(args.happy, rom)[2:]
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        rows = collect(args.core, path, rom, pads[:15221])
        for start, length in CARDS:
            emit(rows, start, length, "movie")
        for start in PIPES:
            emit(rows, start, 542, "movie")
            for label, extra in variations(start):
                rows2 = collect(args.core, path, rom, pads[:start]+extra)
                emit(rows2, start, 542, label)


if __name__ == "__main__":
    main()
