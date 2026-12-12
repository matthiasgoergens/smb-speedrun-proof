import Speedrun.PoleContact

open Speedrun.World11.Castle

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected fall_samples.py output file")
  let rows ← IO.FS.lines file
  unless rows.size == 2560 do throw (IO.userError "expected 512 five-row branches")
  let mut i := 0
  for root in ["happylee", "maru"] do
    let mut feet := 0
    let mut sides := 0
    for branch in [:256] do
      let name := s!"{root}-{branch/64}{branch/16%4}{branch/4%4}{branch%4}"
      let mut prev : Fall := ⟨⟨0,0⟩,0,false,false⟩
      for tick in [:5] do
        let line := rows[i]!
        i := i + 1
        let err := IO.userError s!"unexpected state for {name} tick {tick} in {line}"
        let [label,k,x,v,m,l,b,y,state] := line.splitOn " " | throw err
        unless label == name && k.toNat? == some tick &&
            y.toNat? == some (min 176 (161 + 4*tick)) &&
            state == (if tick == 4 then "0" else "1") &&
            ["0","1"].contains l && ["0","1"].contains b do throw err
        let some pos := x.toInt? | throw err
        let some vel := v.toInt? | throw err
        let some mag := m.toNat? | throw err
        let t : Fall := ⟨⟨pos,vel⟩,mag,l == "1",b == "1"⟩
        if tick == 0 then
          unless pos == -528 && vel == (if root == "maru" then 10464 else 10320) &&
              mag == 40 && !t.left && !t.blocked do throw err
        else if tick < 4 then
          unless (List.range 81).any (fun j => decide (FootContact prev t (Int.ofNat j - 40)))
            do throw err
          if -512 ≤ pos then feet := feet + 1
        else
          unless (List.range 81).any (fun j => decide (SideContact prev t (Int.ofNat j - 40)))
            do throw err
          if -768 ≤ pos then sides := sides + 1
          unless pos ≤ 159 ∧ (pos < -768 ∨ vel ≤ 255) ∧ (25 ≤ mag → pos < 0) do throw err
        prev := t
    IO.println s!"{root} constrained {feet}/768 foot and {sides}/256 side transitions"
