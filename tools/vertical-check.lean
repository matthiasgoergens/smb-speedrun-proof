import Speedrun.VerticalRoute

open Speedrun.World11 Castle Vertical

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected vertical_samples.py output")
  let rows ← IO.FS.lines path
  let mut seen : Std.HashSet String := {}
  let mut name := ""
  let mut tick : Nat := 0
  let mut prev : Sample := ⟨0,0,.slow⟩
  let mut lastX := 0
  let mut localCount := 0
  let mut lostCount := 0
  let mut rejects := 0
  let mut boundary := 0
  for row in rows do
    let bad := IO.userError s!"invalid observation {row}"
    let label :: fields := row.splitOn " " | throw bad
    let some [k,x,y,v,g,_,engine] := fields.mapM String.toInt? | throw bad
    if label == "" || k != tick then throw bad
    let c : Jump.Class := if g == 144 then .fast else if g == 112 then .slow else .medium
    let s : Sample := ⟨y,v,c⟩
    if tick == 0 then
      if name != "" || seen.contains label || x != 2616*256 || y != 144*256 ||
          v != 0 || engine != 8 then throw bad
      seen := seen.insert label
      name := label
    else if label != name then throw bad
    else if engine != 8 then
      if engine != 11 && engine != 4 then throw bad
      boundary := boundary+1
    else
      if x > lastX+640 then throw bad
      if Local (tick-1) prev s then
        localCount := localCount+1
      else if Behind tick x then
        lostCount := lostCount+1
        IO.eprintln s!"behind {row}"
      else
        rejects := rejects+1
        IO.eprintln s!"uncovered {row}"
    prev := s
    lastX := x
    if tick == 237 || engine != 8 then
      name := ""
      tick := 0
    else
      tick := tick+1
  IO.println s!"{seen.size} schedules, {localCount} projected, {lostCount} behind, {boundary} engine changes, {rejects} uncovered"
  if seen.size != 1501 || name != "" || rejects != 0 then
    throw (IO.userError "failed vertical suite")
