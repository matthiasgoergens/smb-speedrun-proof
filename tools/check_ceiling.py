"""Probe the NTSC 1-2 roof with an input-only QuickNES lift route."""

import argparse
from pathlib import Path
import tempfile

from check_turn import CONTROL, project
from replay import read_movie, read_rom, replay


def pad(tick, brake, release):
    if tick <= 1020:
        return 64
    if tick < 1120:
        return 0
    if tick < 1133:
        return 129
    if tick < brake:
        return 385
    if tick < 1390:
        return 65
    return 321 if tick < release else 32


def check(core, path, rom, prefix, brake, release, end):
    states = []

    def record(frame, r):
        tick = frame - CONTROL
        if tick < 1239:
            return
        x, v, _, task, world = project(r)
        y = r[206] + 256*(r[181]-1)
        col = (x//256+3)//16
        tile = r[0x500 + 208*((col//16)%2) + col%16]
        if x < 2720*256:
            raise ValueError(("west", tick, x))
        if states:
            old, speed, height = states[-1][:3]
            if height <= 0 and 170 <= col <= 186 and (tile != 0x52 or y > 0):
                raise ValueError(("support", tick, x, y, tile))
            if (x-old != 16*(v//256) or abs(v//256) > 40 or
                    (v < 6144 and speed > max(2815, v+456)) or v < min(0, speed)-456):
                raise ValueError(("motion", tick, old, speed, x, v))
        elif y > 0 or x > min(2800*256, 40*256+14368+640*(tick-50)):
            raise ValueError(("start", tick, x, y))
        states.append((x, v, y, task, world))

    pads = prefix + [(pad(i, brake, release), 0) for i in range(1006, end+1)]
    for _ in replay(core, path, rom, pads, after_frame=record):
        pass
    if len(states) != end-1238:
        raise ValueError("short replay")
    drop = next((1239+i for i, s in enumerate(states) if s[2] > 0), None)
    print(brake, release, end, max(s[0] for s in states), drop, *states[-1])
    return drop, states[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prefix = read_movie(args.happy, rom)[2:CONTROL+1005+2]
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        print("brake release end peak drop x v y task worldIndex")
        for brake in range(1320, 1336):
            drop, _ = check(args.core, path, rom, prefix, brake, 1404, 1360)
            if (drop is None) != (brake < 1334):
                raise ValueError(("drop", brake, drop))
        for release, tick, world in [(1391, 1414, 2), (1404, 1437, 3)]:
            drop, (x, _, y, task, dest) = check(
                args.core, path, rom, prefix, 1334, release, tick)
            if drop != 1355 or (y, task, dest) != (128, 3, world):
                raise ValueError(("pipe", release, drop, y, task, dest))
            if world == 3 and not 2852 <= x//256 <= 2860:
                raise ValueError(("mouth", x))


if __name__ == "__main__":
    main()
