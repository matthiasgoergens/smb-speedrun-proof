"""Check the 4-2 drop against QuickNES, including all 50 Accel.Frame steps."""

import argparse
from collections import deque
from contextlib import closing
import ctypes as c
from itertools import islice
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from accel_samples import DOWN, UP, nes_pad, observe
from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


ROOT = 6582
LENGTH = 50
# Saved NES buttons in Drop.controls. The Lean check compares the actual
# inputs and air/ground flags to this definition at every witness tick.
WITNESS = [1]*34 + [3, 3, 65, 3, 65, 2] + [129]*8 + [128]*2

CHECK = """
import Speedrun.Drop50
import Speedrun.SelectorChain
open Speedrun.World11.Accel Speedrun.Selector Speedrun.Warps.Drop

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected observations")
  let mut s := { initial with air := true }
  let mut previous := 2
  let mut buttons := 0
  let mut count := 0
  for row in ← IO.FS.lines path do
    let bad := IO.userError row
    let _ :: name :: fields := row.splitOn " " | throw bad
    let some [k,_,pad,x,v,mag,face,moving,running,timer,state,collision,ab] :=
      fields.mapM String.toInt? | throw bad
    if k != count % 51 then throw bad
    if k = 0 then
      s := { initial with air := true }
      unless state == 2 do throw bad
    else
      let input := readInput fun addr => BitVec.ofNat 8 (match addr with
        | 0x6fc => pad.toNat
        | 0x1d => previous
        | 0x0d => buttons
        | _ => 0)
      if input.air != (previous != 0 || state != 0) || (k ≤ 34 && !input.air) then throw bad
      if name == "witness" then
        let want := controls (k.toNat-1)
        if input.pad != want.pad || input.air != want.air || input.grounded != want.grounded then
          throw bad
      if collision != 3 then throw bad
      s := s.next input
    let expected : List Int := [s.x,s.velocity.units,s.magnitude,s.face,s.moving,s.running,s.timer]
    if expected != [x,v,mag,face,moving,running,timer] then
      throw (IO.userError s!"{row} predicted {expected}")
    previous := state.toNat
    buttons := ab.toNat
    count := count + 1
  unless count == 2*130*51 do throw (IO.userError "incomplete observations")
  IO.eprintln "260 openings, 13000 transitions matched Accel.Frame.next"
"""


def cases(original):
    yield "original", original
    masks = {nes_pad(mask): mask for mask in PADS}
    yield "witness", [(masks[b], 0) for b in WITNESS]
    for seed in range(64):
        rng = random.Random(seed)
        yield f"seed-{seed}", [(rng.choice(PADS), 0) for _ in range(LENGTH)]
    full = [mask | vertical for mask in PADS for vertical in (0, UP, DOWN, UP | DOWN)]
    for seed in range(64, 128):
        rng = random.Random(seed)
        yield f"seed-{seed}", [(rng.choice(full), 0) for _ in range(LENGTH)]


def check(core_path, path, rom, movie, output):
    label = movie.stem.replace(" ", "_")
    core = state_api(core_path)
    inputs = read_movie(movie, rom)[2:2+ROOT+LENGTH]
    reference = []
    ram = None

    def capture(frame, view):
        nonlocal ram
        ram = view
        if frame >= ROOT:
            reference.append(bytes(view))

    for _ in replay(core_path, path, rom, inputs, after_frame=capture):
        pass
    if len(reference) != LENGTH+1:
        raise ValueError("incomplete direct replay")
    expected = reference.copy()
    pending = deque(inputs[:ROOT])

    def schedule():
        while pending:
            yield pending.popleft()

    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, ROOT):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("cannot save state")
        for name, pads in cases(inputs[ROOT:]):
            if not core.retro_unserialize(saved, size) or bytes(ram) != expected[0]:
                raise ValueError("cannot restore opening")
            reference[:] = [bytes(ram)]
            pending.extend(pads)
            for _ in pads:
                next(frames)
            if len(reference) != LENGTH+1 or (name == "original" and reference != expected):
                raise ValueError("divergent replay")
            for k, row in enumerate(reference):
                mask = pads[k-1][0] if k else -1
                sample = observe(row)
                line = f"{label} {name} {k} {mask} " + " ".join(map(str, (*sample, row[13])))
                print(line)
                print(line, file=output)
                if (row[14], row[0x75f], row[0x75c], row[0x70e]) != (8, 3, 1, 0):
                    raise ValueError(("outside ordinary 4-2 movement", line))
                if k and (sample[0] != nes_pad(mask) or row[9] != (reference[k-1][9]+1) % 256):
                    raise ValueError(("input or tick mismatch", line))
            x = sample[1]
            if x > 23824 or (name == "witness" and x != 23824):
                raise ValueError(("opening bound or witness mismatch", line))
            if name in ("original", "witness"):
                print(movie.name, name, x, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/"game.nes"
        path.write_bytes(rom)
        source = Path(directory)/"DropCheck.lean"
        source.write_text(CHECK)
        data = Path(directory)/"rows.txt"
        with data.open("w") as output:
            for movie in (args.happy, args.maru):
                check(args.core, path, rom, movie, output)
        subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean", "--run",
                        str(source), str(data)], check=True)


if __name__ == "__main__":
    main()
