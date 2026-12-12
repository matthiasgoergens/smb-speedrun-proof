import Speedrun.Friction

open Speedrun.NES

def main : IO Unit := do
  for pal in [false, true] do
    for (mode, index) in [Pace.run, .walk, .swim].zipIdx do
      for running in [false, true] do
        for intro in [false, true] do
          for turn in [false, true] do
            for speed in List.finRange 256 do
              let magnitude := (signedByte speed).natAbs
              if magnitude > (speedLimit pal).toNat then continue
              let fast := running || magnitude ≥ (if pal then 39 else 33)
              let p := physics pal mode fast intro turn
              for force in ([0, 1, 127, 255] : List (Fin 256)) do
                for mask in List.finRange 4 do
                  let out := (Velocity.mk speed force).friction p mask
                  let inputs := s!"{pal.toNat},{index},{running.toNat},{intro.toNat},{turn.toNat}"
                  IO.println s!"{inputs},{speed},{force},{mask},{out.speed},{out.force}"
