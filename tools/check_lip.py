"""Audit 1-2 staging and buffer stores on a QuickNES core with quicknes-lip.patch."""

import argparse
from collections import Counter
import ctypes as c
from pathlib import Path
import sys
import tempfile

from check_warp import streams
from check_turn import CONTROL
from replay import read_movie, read_rom, replay


class History:
    def __init__(self):
        self.memory = bytearray(0x1ae)
        self.pending = {}
        self.counts = Counter()
        self.cells = 0

    def store(self, pc, dst, value, col, cursor, x, y, stream, old):
        i = dst - 0x500
        if self.memory[i] != old:
            raise ValueError("previous byte")
        if dst == 0x6a0:
            kind = "cursor"
        elif dst >= 0x6a1:
            kind = "stage"
            if pc == 0x992c:
                kind = "pipe"
                if (x >= 13 or dst != 0x6a1+x or y not in (0, 1, 4, 5) or
                        value != (17, 16, 21, 20, 19, 18)[y]):
                    raise ValueError("pipe lookup")
                if y < 2 and col-(1-y) not in (103, 178, 182, 186):
                    raise ValueError("pipe start")
            elif value == 16:
                raise ValueError("unexpected staging source")
        elif pc == 0x94f7:
            kind = "draw"
            if (col, x) != divmod(self.cells, 13) or cursor != col%32 or y != 16*x:
                raise ValueError("column sequence")
            if i != 208*(cursor//16)+cursor%16+y:
                raise ValueError("address")
            staged = self.memory[0x1a1+x]
            if value != (0 if staged < (16, 81, 136, 192)[staged//64] else staged):
                raise ValueError("filter")
            if value == 16:
                kind = "lip"
                if col not in (103, 178, 182, 186):
                    raise ValueError("unexpected lip")
            self.cells += 1
        elif pc == 0xbd4b:
            kind = "save"
            if x > 1 or value != 35:
                raise ValueError("block slot")
            self.pending[x] = (dst, old)
        elif pc == 0xbef4:
            kind = "replace"
            addr, saved = self.pending[x]
            if dst != addr or value not in (0, 196, saved):
                raise ValueError("block replacement")
        else:
            kind = "edit"
            if value == 16:
                raise ValueError("unexpected edit")
        self.memory[i] = value
        self.counts[kind] += 1
        return kind


def controls():
    """Exercise a delayed lip restore and reject wrong addresses or provenance."""
    def reject(history, record, reason):
        try:
            history.store(*record)
        except ValueError as error:
            if str(error) == reason:
                return
            raise
        raise ValueError(("control accepted", record))

    h = History()
    reject(h, (0x992c, 0x6a9, 16, 180, 20, 8, 1, 150, 0), "pipe start")
    reject(h, (0x9b9d, 0x6a9, 16, 178, 18, 8, 1, 150, 0), "unexpected staging source")
    reject(h, (0x94f7, 0x510, 0, 0, 0, 0, 0, 0, 0), "address")
    # Synthetic state immediately before the first warp mouth is rendered.
    h.cells = 178*13+8
    h.store(0x992c, 0x6a9, 16, 178, 18, 8, 1, 150, 0)
    h.store(0x94f7, 0x652, 16, 178, 18, 8, 128, 150, 0)
    h.store(0xbd4b, 0x652, 35, 179, 19, 1, 128, 150, 16)
    reject(h, (0xbef4, 0x654, 16, 181, 21, 1, 128, 150, 0), "block replacement")
    h.store(0xbef4, 0x652, 16, 181, 21, 1, 128, 150, 35)


def run(core, path, rom, movie, maru):
    lib = c.CDLL(str(core.resolve()))
    count = c.c_uint.in_dll(lib, "retro_lip_count")
    rows = ((c.c_uint*9)*2048).in_dll(lib, "retro_lip_samples")
    for label, pads in streams(read_movie(movie, rom)[2:], maru):
        history = History()
        done = False
        count.value = 0

        def capture(frame, r):
            nonlocal done
            size = count.value
            count.value = 0
            if done or frame < CONTROL-35:
                return
            if size > len(rows):
                raise ValueError("sample overflow")
            if frame == CONTROL-35:
                if any(r[0x500:0x6ae]):
                    raise ValueError("uncleared buffer")
                return
            for k in range(size):
                record = tuple(rows[k])
                try:
                    event = history.store(*record)
                except (ValueError, KeyError) as e:
                    raise ValueError((movie.name, label, frame, record, history.cells)) from e
                print(movie.name, label, frame, event, *record)
            if history.memory != bytes(r[0x500:0x6ae]) or history.cells%13:
                raise ValueError(("reconstruction", movie.name, label, frame))
            if frame >= CONTROL and (r[0x772] != 3 or r[0x75f] == 3):
                done = True

        for _ in replay(core, path, rom, pads[:CONTROL+1340], after_frame=capture):
            pass
        if label in ("original", "retimed") and (
                not done or history.cells != 2600 or history.counts["lip"] != 4):
            raise ValueError(("control", movie.name, label, history.counts))
        print(movie.name, label, history.cells, history.counts, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    controls()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        run(args.core, path, rom, args.happy, False)
        run(args.core, path, rom, args.maru, True)


if __name__ == "__main__":
    main()
