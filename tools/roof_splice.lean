import Speedrun.RoofWitness

open Speedrun.Warps.Roof

/-- Compare every observation used by the kernel-checked witness. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected roof trace")
  let rows ← IO.FS.lines path
  unless rows.size = 476 do throw (IO.userError "incomplete roof trace")
  for i in [:rows.size] do
    let line := rows[i]!
    let [tick, x, v, kind] := line.splitOn " " | throw (IO.userError line)
    unless tick.toNat? = some i ∧ x.toInt? = some (pos i) do
      throw (IO.userError s!"position mismatch at {line}")
    if i ≤ 32 then
      let s := opening i
      let expected := match s.kind with
        | .right => "right"
        | .jump => "jump"
        | .other => "other"
      unless v.toInt? = some s.v ∧ kind = expected do
        throw (IO.userError s!"opening mismatch at {line}")
    if 385 ≤ i ∧ i ≤ 432 then
      unless v.toInt? = some (vel i) do
        throw (IO.userError s!"velocity mismatch at {line}")
  IO.println "475 updates match Roof.witness"
