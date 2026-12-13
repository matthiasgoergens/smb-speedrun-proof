import Speedrun.MainWitness

open Speedrun.Warps Speedrun.Warps.MainWitness Speedrun.World11.Accel

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected main-room trace")
  let rows ← IO.FS.lines path
  unless rows.size = 589 do throw (IO.userError "expected 588 updates")
  for i in [:rows.size] do
    let line := rows[i]!
    let [tick,x,v,face,moving,running,timer,buttons,camera] := line.splitOn " "
      | throw (IO.userError line)
    unless tick.toNat? = some i ∧ x.toInt? = some (pos i) do
      throw (IO.userError s!"position mismatch at {line}, expected {pos i}")
    if 201 ≤ i ∧ i ≤ 219 then
      unless v.toInt? = some (driftSpeed i) ∧ face = "1" ∧ camera = "357" do
        throw (IO.userError s!"drift mismatch at {line}")
    if i = 588 ∧ camera != "1216" then throw (IO.userError s!"pipe mismatch at {line}")
    if i ≤ 50 ∨ (219 ≤ i ∧ i ≤ 259) then
      let s := if i ≤ 50 then Drop.play i else recover (i-219)
      unless v.toInt? = some s.velocity.units ∧ face.toNat? = some s.face ∧
          moving.toNat? = some s.moving ∧ running.toNat? = some s.running ∧
          timer.toNat? = some s.timer do
        throw (IO.userError s!"movement mismatch at {line}")
      if i ≠ 0 ∧ i ≠ 219 then
        let input := if i ≤ 50 then Drop.controls (i-1) else pad (i-220)
        unless buttons.toNat? = some input.pad do
          throw (IO.userError s!"input mismatch at {line}")
  IO.println "588 updates match MainWitness.room"
