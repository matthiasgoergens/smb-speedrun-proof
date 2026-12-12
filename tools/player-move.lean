import Speedrun.HorizontalBytes

open Speedrun.NES

def main : IO Unit := do
  for speed in List.finRange 256 do
    for fraction in List.finRange 256 do
      -- Force page underflow/overflow in the direction of motion.
      let edge : Fin 256 := if speed.val < 128 then 255 else 0
      let x : PlayerX := ⟨edge, edge, fraction⟩
      let flags : List (Fin 256) := if fraction = 0 then [0, 255] else [0]
      for flag in flags do
        let (y, a) := x.playerMove speed flag
        IO.println s!"{edge},{edge},{fraction},{speed},{flag},{y.page},{y.pixel},{y.fraction},{a}"
