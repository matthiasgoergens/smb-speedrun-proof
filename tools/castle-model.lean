import Speedrun.Castle

open Speedrun.World11.Castle

def main : IO Unit := do
  for d in List.finRange 4 do
    for a in ([0, 11, 28, 33] : List (Fin 256)) do
      for running in [false, true] do
        for f in List.finRange 16 do
          let fraction : Fin 256 := ⟨f.val * 16, by omega⟩
          let s : History := ⟨d, a, running, fraction⟩
          let some walk := (List.range 129).find? (fun t =>
              decide ((3267-3179)*256 ≤ fraction.val + s.profile.distance (t-48)))
            | throw (IO.userError "door not reached")
          let fields := [d.val, a.val, if running then 40 else 0, fraction.val, walk]
          let velocities := [1,2,3,4].map s.profile.raw
          IO.println (String.intercalate " " ((fields ++ velocities).map toString))
