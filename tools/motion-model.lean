import Speedrun.HorizontalMotion

open Speedrun.NES

def main : IO Unit := do
  for byte in [:256] do
    let speed := if byte < 128 then (byte : Int) else (byte : Int) - 256
    let next := (HorizontalPosition.mk 0 0).integrate speed
    IO.println s!"{byte},{next.units}"
