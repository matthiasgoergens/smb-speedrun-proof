import Speedrun.SelectorChain

open Speedrun.World11 Accel Speedrun.Selector Speedrun.NES

def observation (s : Frame) : List Int :=
  [s.x,s.velocity.units,s.magnitude,s.face,s.moving,s.running,s.timer]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected accel_samples.py output")
  let mut seen : Std.HashSet String := {}
  let mut name := ""
  let mut tick : Nat := 0
  let mut s := initial
  let mut previousState : Int := 0
  let mut previousAB : Int := 0
  let mut launches := 0
  let mut landings := 0
  for row in ← IO.FS.lines path do
    let bad := IO.userError s!"invalid observation {row}"
    let label :: fields := row.splitOn " " | throw bad
    let some [k,pad,x,v,mag,face,moving,running,timer,state,collision,ab,spring,left,right,adder] :=
      fields.mapM String.toInt? | throw bad
    if label == "" || k != tick || collision != 3 || pad < 0 || pad > 255 ||
        spring != 0 || ab != pad / 64 * 64 ||
        state < 0 || state > 2 then throw bad
    if tick == 0 then
      if seen.contains label || state != 0 || pad != 0 then throw bad
      seen := seen.insert label
      name := label
      s := initial
    else
      if name != label then throw bad
      let i := readInput fun addr => BitVec.ofNat 8 (match addr with
        | 0x6fc => pad.toNat
        | 0x1d => previousState.toNat
        | 0x0d => previousAB.toNat
        | _ => 0)
      if i.air != (previousState != 0 || state != 0) then throw bad
      if i.grounded && i.air then launches := launches + 1
      if i.air && state == 0 then landings := landings + 1
      let p := physics false (s.mode i) s.fast false s.turn
      if [left,right,adder] != [(p.left.val : Int),p.right.val,p.adder] then
        throw (IO.userError s!"{row} predicted {p.left.val} {p.right.val} {p.adder}")
      let t := s.next i
      if tick ≤ 22 && s.air && s.face != 1 && !i.air then throw bad
      if ¬ Dash.Step (tick-1) s.project.sample t.project.sample then throw bad
      s := t
    if observation s != [x,v,mag,face,moving,running,timer] then
      throw (IO.userError s!"{row} predicted {observation s}")
    previousState := state
    previousAB := ab
    tick := (tick + 1) % 33
  if tick != 0 || seen.isEmpty then throw (IO.userError "incomplete sample")
  IO.println s!"{seen.size} openings, {seen.size * 32} transitions matched"
  IO.println s!"{launches} launches, {landings} landings"
