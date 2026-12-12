"""Replay both last inputs and probe 8-4 jumps at the critical collision."""

import argparse
from collections import deque
from contextlib import closing
import ctypes as c
from itertools import islice
from pathlib import Path
import tempfile

from hop_search import state_api
from replay import read_movie, read_rom, replay

ROOT = 17821


def replay_end(core, path, rom, movie, last, axe, enemy):
    pads = read_movie(movie, rom)[2:]
    if max(i for i, p in enumerate(pads, 1) if p != (0, 0)) != last:
        raise ValueError("unexpected last input")
    for stop in (last, last-1):
        contacts = []
        spawn = axe-110
        pauses = []
        word = 0xa500

        def capture(frame, r):
            nonlocal word
            if stop == last and 3 <= frame <= spawn+4:
                actual = 256*r[0x7a7]+r[0x7a8]
                if frame > 3:
                    next_word = word//2 + 32768*((word//512 + word//2) % 2)
                    if actual == word:
                        pauses.append(frame)
                    else:
                        word = next_word
                if word != actual:
                    raise ValueError(("random clock", frame, actual, word))
            if stop == last and spawn-1 <= frame <= spawn+76:
                i = frame-spawn
                if (r[23] == 45) != (i >= 0):
                    raise ValueError(("enemy slot", frame))
                if i >= 0:
                    print(spawn, i, 256*r[111]+r[136], r[208], r[0x418],
                          r[0x7a8], r[0x6dc], r[9], file=enemy)
            if r[0x770] == 2:
                contacts.append(frame)

        for _ in replay(core, path, rom, pads[:stop]+[(0, 0)]*180, after_frame=capture):
            pass
        print(movie.name, stop, contacts[:1], pauses)
        if stop == last and len(pauses) != 19:
            raise ValueError("unexpected pause count")
        if contacts[:1] != ([axe] if stop == last else []):
            raise ValueError("unexpected axe contact")


def probe(core_path, path, rom, movie, output):
    core = state_api(core_path)
    pads = read_movie(movie, rom)[2:]
    pending = deque(pads[:ROOT])
    ram = None

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, r):
        nonlocal ram
        ram = r

    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, ROOT):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        root = bytes(ram)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        for speed, hold, safe in [(40, 22, False)] + [
                (speed, hold, True) for speed in (8, 18, 40) for hold in range(1, 36)]:
            if not core.retro_unserialize(saved, size) or bytes(ram) != root:
                raise ValueError("restore failed")
            # Synthetic launch from the bridge, with a chosen speed class.
            ram[206], ram[29], ram[159], ram[0x433] = 128, 0, 0, 0
            ram[87] = ram[0x700] = speed
            if safe:
                ram[0x79e] = 90
            pending.extend([(385, 0)]*hold+[(0, 0)]*(60-hold))
            hit = death = None
            count = 0
            for i in range(1, 61):
                next(frames)
                r = ram
                if i == 10 and speed == 40 and hold == 22:
                    left = r[0x71a]*256+r[0x71c]
                    print("collision", safe, r[9], left, list(r[0x4ac:0x4b0]),
                          list(r[0x4b4:0x4b8]), r[14])
                if r[14] == 11 and death is None:
                    death = i
                if r[0x770] == 2 and hit is None:
                    hit = i
                if safe and hit is None and death is None and r[29] == 1:
                    if count+1 != i:
                        raise ValueError("non-contiguous jump")
                    count += 1
                    y = 256*r[206]+r[0x416]
                    v = 256*((r[159]+128) % 256-128)+r[0x433]
                    print(speed, hold, i, y, v, file=output)
            print("jump", speed, hold, safe, count, hit, death)
            if safe and count < 10:
                raise ValueError("short jump")
            if speed == 40 and hold == 22 and (hit, death) != (
                    (44, None) if safe else (None, 10)):
                raise ValueError("unexpected critical jump")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "n1", "output", "enemy"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        with args.enemy.open("w") as enemy:
            replay_end(args.core, path, rom, args.happy, 17847, 17865, enemy)
            replay_end(args.core, path, rom, args.n1, 17844, 17866, enemy)
        with args.output.open("w") as output:
            probe(args.core, path, rom, args.happy, output)


if __name__ == "__main__":
    main()
