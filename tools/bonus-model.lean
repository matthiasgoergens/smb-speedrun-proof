import Speedrun.NormalRoute

open Speedrun.World11.Bonus

def main : IO Unit := do
  for k in [:7] do
    IO.println s!"wall {45+k} {edgeX k}"
  for k in [:49] do
    let p := traverse k
    IO.println s!"run {51+k} {p.x} {p.v} {repr p.kind}"
  for j in [:32] do
    let s := launch (j+1)
    let c := crossing s 58
    for k in [:c+12] do
      let t := s.after (k+1)
      IO.println s!"air {j+1} {k+1} {t.y + 128*256} {t.v} {c}"
