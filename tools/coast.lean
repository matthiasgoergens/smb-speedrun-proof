import Speedrun.Coast

open Speedrun.Warps.Coast

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected jump samples")
  let mut count := 0
  let mut cases := 0
  let mut failures := 0
  let mut index := 0
  for line in ← IO.FS.lines file do
    let [speed, hold, tick, pos, vel] := line.splitOn " " | throw (IO.userError line)
    let some h := hold.toNat? | throw (IO.userError line)
    let some i := tick.toNat? | throw (IO.userError line)
    let some y := pos.toInt? | throw (IO.userError line)
    let some v := vel.toInt? | throw (IO.userError line)
    let a ← match speed with
      | "8" => pure Arc.walk
      | "18" => pure Arc.medium
      | "40" => pure Arc.run
      | _ => throw (IO.userError line)
    if i == 1 then
      if cases > 0 && index < 10 then throw (IO.userError "short trace")
      cases := cases + 1
      index := 0
    unless i == index+1 && h == (cases-1)%35+1 &&
        a == (if cases ≤ 35 then .walk else if cases ≤ 70 then .medium else .run) do
      throw (IO.userError line)
    let s := atTick a h i
    if s.y != y || s.v != v then
      failures := failures + 1
      if failures ≤ 5 then IO.println s!"{line} expected {s.y} {s.v}"
    index := i
    count := count + 1
  IO.println s!"{cases} jumps, {count} updates, {failures} failures"
  unless cases == 105 && index ≥ 10 && failures == 0 do
    throw (IO.userError "jump checks failed")
