import Speedrun.PoleWindow

open Speedrun.World11.Castle.Window

def main : IO Unit := do
  for x in [3152:3168] do
    for y in [144:192] do
      for sign in [0:2] do
        let result := (contact x y (sign == 1)).getD (-1)
        IO.println s!"{x} {y} {sign} {result}"
