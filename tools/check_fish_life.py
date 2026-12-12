# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Test slot 5 after a rewind with edited inputs and synthetic fish states."""

import argparse
from collections import deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import tempfile

from check_loop_trace import streams
from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


ROOT = 16706


def trials():
    yield None, None, None
    for mask in (None, *PADS):
        yield mask, 120, 0
    for y, v in product((0, 8, 255, 256, 511), (0, 227, 242, 768, 1280, 1407)):
        yield None, y, v


def position(m):
    return (65536*m[0xbb]+256*m[0xd4]+m[0x41c], 256*m[0xa5]+m[0x439])


def check_step(y, v, z, w):
    if z != y+v:
        return False
    if v >= 1024:
        return w >= 1024
    wrap = 1 <= z//256 % 256 <= 15 and v%256 >= 227 and w == v+29-256
    return v+13 <= w <= v+29 or wrap


def check(core_path, path, rom, pads):
    pending = deque(pads[:ROOT])
    core = state_api(core_path)
    m = None

    def capture(frame, view):
        nonlocal m
        m = view

    def schedule():
        while pending:
            yield pending.popleft()

    print("mask y speed inside wraps cleared return")
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, ROOT):
            pass
        root = bytes(m)
        if (m[0x725], m[0x726], m[0x745], m[0x73d], m[15:21]) != (16, 0, 12, 17, [0]*6):
            raise ValueError("unexpected initial checkpoint")
        if 256*m[0x71a]+m[0x71c] != 3729:
            raise ValueError("checkpoint camera differs from Plant.control")
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        for mask, start, speed in trials():
            if not core.retro_unserialize(saved, size) or bytes(m) != root:
                raise ValueError("restore failed")
            if start is not None:
                m[20], m[27] = 1, 20
                m[0xbb], m[0xd4] = divmod(start, 256)
                m[0x41c] = 0
                m[0xa5], m[0x439] = divmod(speed, 256)
            cleared = returned = None
            steps = wraps = 0
            for i, pad in enumerate(pads[ROOT:], 1):
                active = start is not None and cleared is None
                y, v = position(m)
                pending.append((mask, 0) if mask is not None and i <= 40 else pad)
                next(frames)
                col = 16*m[0x725]+m[0x726]
                if i == 1 and col != 192:
                    raise ValueError("missing rewind")
                if active:
                    z, w = position(m)
                    if not m[20]:
                        if y < 512*256:
                            raise ValueError(("early clear", i, y))
                        cleared = i
                    elif y >= 512*256 or m[27] != 20 or not check_step(y, v, z, w):
                        raise ValueError(("gravity", mask, start, speed, i, y, v, z, w))
                    else:
                        steps += int(z < 512*256)
                        wraps += int(v < 1024 and w < v)
                if col == 256:
                    returned = i
                    break
            print(mask, start, speed, steps, wraps, cleared, returned)
            if start is not None and (cleared is None or steps > 234):
                raise ValueError("survival")
            if start == 120 and cleared != 132:
                raise ValueError("unexpected clearance")
            if mask is None and returned != 462:
                raise ValueError("unexpected return")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "movie"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    pads = next(p for name, p, _ in streams(read_movie(args.movie, rom)[2:]) if name == "repeat")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"game.nes"
        path.write_bytes(rom)
        check(args.core, path, rom, pads)


if __name__ == "__main__":
    main()
