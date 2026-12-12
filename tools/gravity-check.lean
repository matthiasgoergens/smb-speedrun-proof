import Speedrun.JumpFlight

open Speedrun.World11 Jump Descent

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected gravity_samples.py output")
  let rows ← IO.FS.lines file
  let mut seen : Std.HashSet String := {}
  let mut name := ""
  let mut tick := 0
  let mut c := Class.slow
  let mut s := init c 176 0
  let mut checks := 0
  let mut slow := 0
  let mut three := 0
  let mut peak := 0
  for row in rows do
    let bad := IO.userError s!"unexpected jump row {row}"
    let label :: fields := row.splitOn " " | throw bad
    let some [k,y,v,a,state,engine,pressed,bits] := fields.mapM String.toInt? | throw bad
    if label == "" || k != tick || engine != 8 || a < 0 || a > 40 ||
        bits < 0 || bits > 3 || pressed < 0 || pressed > 1 then throw bad
    if k == 0 then
      if name != "" || seen.contains label || v != 0 || state != 0 || pressed != 0 then throw bad
      name := label
      seen := seen.insert label
      c := if a < 16 then .slow else if a < 25 then .medium else .fast
      let ground := if name.contains "staircase" then 48 else 176
      if y / 256 != ground then throw bad
      -- Launch clears the previous fraction. Hold until the first release.
      s := init c ground 72
      checks := 0
    else
      if label != name || k > 72 || (k == 1 && pressed == 0) then throw bad
      if pressed == 0 then s := {s with hold := 0}
      s := step c s
      if s.y ≥ 176*256 then
        if state != 0 || v != 0 || y != 176*256 + s.y%256 || checks < 2 then throw bad
        if checks == 3 then three := three+1
        name := ""
        tick := 0
        continue
      if state != 1 || s.y != y || s.v != v then throw bad
      peak := max peak v
      if v ≥ 0 && y ≥ 165*256 then
        if checks == 0 && v < 1024 then slow := slow+1
        checks := checks+1
        if v < 864 || checks > 3 then throw bad
    tick := tick+1
  if name != "" || seen.size != 1542 then throw (IO.userError "incomplete gravity suite")
  IO.println s!"{seen.size} jumps, {rows.size} rows, {slow} slow entries, {three} with three checks, peak {peak}"
