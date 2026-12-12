"""Measure 8-3 finish timing with controlled timer digits at pole contact."""

import argparse
import tempfile
from pathlib import Path

from replay import read_movie, read_rom, replay


def probe(core, path, rom, movie, grab, digit):
    pads = read_movie(movie, rom)[2:]
    last = None
    events = {}

    def capture(frame, ram):
        nonlocal last
        if grab == 14513 and 14510 <= frame < grab:
            x = 65536*ram[0x6d] + 256*ram[0x86] + ram[0x400] - 3414*256
            v = ((ram[0x57] + 128) % 256 - 128)*256 + ram[0x705]
            if (x, v) != [(16, 136), (0, -72), (-16, -72)][frame-14510]:
                raise ValueError(("changed low approach", frame, x, v))
        if frame == grab == 14513:
            if (ram[0x45], ram[0x700], ram[0x703] != 0, ram[0x400]) != (1, 1, True, 0):
                raise ValueError("changed low grab history")
        if frame == grab == 14487:
            if (ram[0xce], ram[0x416], ram[0x41c]) != (17, 64, 109):
                raise ValueError("changed slide entry")
        if frame < grab or "arm" in events:
            return
        if frame == grab and digit is not None:
            ram[0x7fa] = digit
        engine, task = ram[14], ram[0x746]
        x = ram[0x6d] * 256 + ram[0x86]
        timer = ram[0x7f8]*100 + ram[0x7f9]*10 + ram[0x7fa]
        state = engine, task, ram[0x6d7]
        if state != last:
            print(movie.name, digit, frame, *state, timer, x, ram[0x789])
            last = state
        if frame == grab:
            events["timer"] = timer
        if engine == 5:
            events.setdefault("release", frame)
        if task == 2:
            events.setdefault("door", frame)
        if task == 4:
            events["arm"] = frame

    for _ in replay(core, path, rom, pads[:grab+650], after_frame=capture):
        pass
    wait = events["door"] - grab
    extra = events["arm"] - events["door"] - events["timer"] - 33
    expected = (244, 61, 173) if grab == 14487 else (242, 0, 147)
    timer = expected[0] if digit is None else 240 + digit
    if (events["timer"], events["release"] - grab, wait) != (timer, *expected[1:]):
        raise ValueError(("changed pole sequence", events))
    if extra != (65 if digit == 3 else 0):
        raise ValueError(("unexpected firework timing", events, extra))
    print("result", movie.name, digit, events["timer"], events["release"]-grab, wait, extra)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for movie, grab in ((args.happy, 14487), (args.maru, 14513)):
            for digit in (None, 2, 3, 4):
                probe(args.core, path, rom, movie, grab, digit)


if __name__ == "__main__":
    main()
