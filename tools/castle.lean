import Speedrun.Swim
import Speedrun.CastleRuns

open Speedrun.World11 Speedrun.Warps

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected opening traces")
  let mut prev : Dash.Sample := ⟨0,0,.right⟩
  let mut count := 0
  let mut failures := 0
  let mut lines := 0
  let mut early := true
  let mut late := true
  for line in ← IO.FS.lines file do
    let [movie, room, seed, tick, pos, speed, face] := line.splitOn " " |
      throw (IO.userError line)
    let some k := tick.toNat? | throw (IO.userError line)
    let some x := pos.toInt? | throw (IO.userError line)
    let some v := speed.toInt? | throw (IO.userError line)
    unless k == lines % 41 && movie.toNat? == some (lines / 6765) &&
        room.toNat? == some (lines / 1353 % 5 + 1) &&
        seed.toInt? == some ((lines / 41 % 33 : Nat) - (1 : Int)) do
      throw (IO.userError line)
    lines := lines + 1
    let kind ← match face with
      | "right" => pure Dash.Kind.right
      | "other" => pure Dash.Kind.other
      | "jump" => pure Dash.Kind.jump
      | _ => throw (IO.userError line)
    let s : Dash.Sample := ⟨x,v,kind⟩
    if k == 0 then
      early := true
      late := true
      unless v == 0 do throw (IO.userError line)
    else
      count := count + 1
      let good := if room == "4" then
          decide (Swim.Step (k-1) ⟨prev.x,prev.v,decide (prev.kind = .right)⟩
            ⟨x,v,decide (kind = .right)⟩)
        else if room == "1" then decide (x - prev.x ≤ 640)
        else decide (Dash.Step (k-1) prev s)
      if room == "1" then
        let delta := x - prev.x
        if k == 26 then early := decide (x < 61*256)
        if 26 < k && k ≤ 35 then
          early := early && decide (delta ≤ 16*CastleRuns.release (k-27))
        if k ≤ 30 then
          late := late && decide (delta ≤ 16*CastleRuns.falling (k-1))
        else if k ≤ 39 then
          late := late && decide (delta ≤ 16*CastleRuns.release (k-31))
      unless good && (early || late) do
        IO.println s!"failed {line} after {repr prev}"
        failures := failures + 1
    prev := s
  IO.println s!"{count} updates, {failures} failures"
  unless count == 13200 && lines == 13530 && failures == 0 do
    throw (IO.userError "castle sample check failed")
