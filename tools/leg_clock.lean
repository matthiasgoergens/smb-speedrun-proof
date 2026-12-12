import Speedrun.LegClock

open Speedrun.Warps.DrawClock

/-- Rows after the frame-3 seed, in order. The early pause still
reaches 8-2 control, then diverges from the reference route. -/
def check (lines : Array String) (label : String) (n : Nat) : IO Unit := do
  let cuts := ["control","1-2","4-1","4-2","8-1","8-2","8-3","castle"]
  let relevant := lines.filterMap fun line =>
    match line.splitOn " " with
    | name :: event :: data =>
      if name == label && cuts.contains event then some (event,data) else none
    | _ => none
  unless relevant.size == n do throw (IO.userError s!"{label} has {relevant.size} cuts")
  let mut endFrame := 3
  let mut phase := 0
  let mut shifts := 0
  for (event,data) in relevant, cut in cuts, stage in course do
    let some [frame,elapsed,ticks,missed,paused,disabled,total,p,_,_,_] :=
      data.mapM String.toNat? | throw (IO.userError s!"bad row {label} {event}")
    let fee := stage.price
    let extra := if label == "pause-start" && cut == "1-2" then 64 else 0
    phase := (phase + 21 - fee.ticks % 21) % 21
    shifts := shifts + fee.ticks + extra
    let duration := fee.ticks + fee.missed + extra
    endFrame := endFrame + duration
    unless event == cut && frame == endFrame && elapsed == duration &&
        ticks == fee.ticks && missed == fee.missed && paused == extra &&
        disabled == 0 && total == shifts && p == phase do
      throw (IO.userError s!"mismatch at {label} {cut} on frame {frame}")
  IO.println s!"{label} matched {n} intervals through frame {endFrame}, phase {phase}"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected draw clock report")
  let lines ← IO.FS.lines file
  for name in ["happy","n1","maru"] do check lines name 8
  check lines "pause-start" 6
