import Speedrun.AccelModel

open Speedrun.World11 Accel

def observation (s : Frame) : List Int :=
  [s.x,s.velocity.units,s.magnitude,s.face,s.moving,s.running,s.timer]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected accel_samples.py output")
  let mut seen : Std.HashSet String := {}
  let mut name := ""
  let mut tick : Nat := 0
  let mut s := initial
  let mut grounded := true
  for row in ← IO.FS.lines path do
    let bad := IO.userError s!"invalid observation {row}"
    let label :: fields := row.splitOn " " | throw bad
    let some [k,pad,x,v,mag,face,moving,running,timer,state,mask] :=
      fields.mapM String.toInt? | throw bad
    if label == "" || k != tick || mask != 3 || pad < 0 || pad > 255 ||
        state < 0 || state > 2 then throw bad
    if tick == 0 then
      if seen.contains label || state != 0 || pad != 0 then throw bad
      seen := seen.insert label
      name := label
      s := initial
    else
      if name != label then throw bad
      let air := !grounded || state != 0
      let t := s.next ⟨pad.toNat,grounded,air⟩
      if tick ≤ 22 && s.air && s.face != 1 && !air then throw bad
      if ¬ Dash.Step (tick-1) s.project.sample t.project.sample then throw bad
      s := t
    if observation s != [x,v,mag,face,moving,running,timer] then
      throw (IO.userError s!"{row} predicted {observation s}")
    grounded := state == 0
    tick := (tick + 1) % 33
  if tick != 0 || seen.isEmpty then throw (IO.userError "incomplete sample")
  IO.println s!"{seen.size} openings, {seen.size * 32} transitions matched"
