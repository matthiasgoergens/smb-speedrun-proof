"""Check the NTSC 1-2 warp layout in Lean, then trace the parser in QuickNES."""

import argparse
from collections import Counter
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

from check_turn import CONTROL
from hop_search import PADS
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay
from wall_sweep import edits


def prove(rom, directory):
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    objects = list(prg[0x2c37:0x2cd8])
    if objects[-1] != 0xfd or 0xfd in objects[:-1:2]:
        raise ValueError("unexpected 1-2 stream boundary")
    numbers = list(prg[0x7f2:0x801])
    earlier = objects.copy()
    earlier[-3] -= 32  # Move the last command two columns left.
    source = directory / "Gate.lean"
    source.write_text(f"""import Speedrun.WarpGate
open Speedrun.Warps.WarpGate
example : table = {numbers} := by decide +kernel
example : scan {earlier} 0 = [.lock 178, .warp 196] := by decide +kernel
theorem fromStream : Entry (scan {objects} 0) edge → 2816 ≤ edge := by
  rw [show scan {objects} 0 = layout by decide +kernel]
  exact threshold
#print axioms fromStream
""")
    result = subprocess.run(
        ["nice", "ionice", "-c", "3", "lake", "env", "lean", str(source)],
        check=True, text=True, stdout=subprocess.PIPE,
    )
    print(result.stdout, file=sys.stderr, end="")
    if "'fromStream' depends on axioms: [propext, Classical.choice, Quot.sound]" not in result.stdout.splitlines():
        raise ValueError("missing warp proof")


def sample(r):
    return (r[0x71a]*256+r[0x71c], r[0x73d], 16*r[0x725]+r[0x726],
            r[0x71f], r[0x723], r[0x6d6], r[0x72c])


def check(prev, row):
    edge, rem, col, task, lock, value, offset = row
    old, credit, column, count, locked, ctrl, _ = prev
    if edge < old:
        raise ValueError("screen origin decreased")
    balance = (credit+edge-old) % 256
    event = "stall"
    if task != count:
        if task != (count-1) % 8:
            raise ValueError("task order")
        if not count:
            if not 32 <= balance < 160:
                raise ValueError("unpaid batch")
            balance -= 32
        if task % 4 == 0:
            column += 1
        event = "core" if task in (7, 3) else "tick"
    if (rem, col) != (balance, column):
        raise ValueError("scroll accounting")
    if (lock, value) == (locked, ctrl):
        return event
    if locked == 1 and (lock, value) == (0, ctrl+1):
        return "bump"
    if event == "core" and lock == 1-locked:
        if (col, offset, value) == (178, 150, ctrl):
            return "toggle"
        if (col, offset, value) == (198, 160, 4):
            return "write"
    raise ValueError("unrecognised lock or warp write")


def streams(pads, maru):
    yield "original", pads
    if maru:
        fork = 1072
        suffix = next(s for label, _, s in edits(pads, fork, "early")
                      if label == (1179, 15, 1224))
        yield "retimed", pads[:CONTROL+fork]+suffix
    for mask in PADS:
        start = CONTROL+1185
        yield str(mask), pads[:start] + [(mask, 0)]*45 + [(129, 0)]*110


def run(core, path, rom, movie, maru):
    counts = Counter()
    for label, pads in streams(read_movie(movie, rom)[2:], maru):
        prev = None
        events = []
        entered = False

        def capture(frame, r):
            nonlocal prev, entered
            if frame < CONTROL or entered:
                return
            row = sample(r)
            if r[231]+256*r[232] != 0xac37:
                raise ValueError(("stream pointer", frame))
            if prev is None:
                if row != (0, 0, 24, 0, 0, 0, 16):
                    raise ValueError(("initial state", row))
                event = "load"
            else:
                try:
                    event = check(prev, row)
                except ValueError as error:
                    raise ValueError((movie.name, label, frame, prev, row)) from error
            if event in ("toggle", "write", "bump"):
                events.append((event, frame-CONTROL, row[0]))
            if r[0x75f] == 3:
                if r[14] != 3 or row[5] != 4 or r[0x86] >= 96 or row[0] < 2816:
                    raise ValueError(("destination", row))
                entered = True
            counts[event] += 1
            print(movie.name, label, frame-CONTROL, event, *row, int(entered))
            prev = row

        for _ in replay(core, path, rom, pads[:CONTROL+1340], after_frame=capture):
            pass
        seq = [e for e, _, _ in events]
        if seq not in (["toggle", "bump"], ["toggle", "bump", "write"]):
            raise ValueError((label, events))
        if label in ("original", "retimed") and not entered:
            raise ValueError(("missing control entry", label))
        print(movie.name, label, events, entered, file=sys.stderr)
    print(movie.name, counts, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as name:
        directory = Path(name)
        prove(rom, directory)
        path = directory / "game.nes"
        path.write_bytes(rom)
        run(args.core, path, rom, args.happy, False)
        run(args.core, path, rom, args.maru, True)


if __name__ == "__main__":
    main()
