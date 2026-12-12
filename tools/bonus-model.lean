import Speedrun.NormalRoute

open Speedrun.World11.Bonus

def main : IO Unit := do
  for k in [:35] do
    let t := entry k
    IO.println s!"entry {k} {t.y} {t.v}"
  for k in [:18] do
    let s := ascentSample k
    let t := lift true 10 k
    IO.println s!"lift {34+k} {s.x} {s.velocity.units} {s.absolute} {t.y} {t.v}"
  for k in [:49] do
    let p := traverse k
    IO.println s!"run {51+k} {p.x} {p.v} {repr p.kind}"
  for j in [:32] do
    let s := launch (j+1)
    let c := crossing s 58
    for k in [:c+12] do
      let t := s.after (k+1)
      IO.println s!"air {j+1} {k+1} {t.y + 128*256} {t.v} {c}"
