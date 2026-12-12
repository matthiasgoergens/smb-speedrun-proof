import Speedrun.Snapshot

open Speedrun.Warps.Snapshot

/-- Each run begins at offset zero, including failed prefixes. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a trace file")
  let mut prev := start 0
  let mut next := 0
  let mut runs := 0
  let mut ticks := 0
  for line in ← IO.FS.lines file do
    let some [i,e,r,c,t,f,x] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"invalid trace row {line}")
    let row : Row := ⟨e,r,c,t,f,x⟩
    if i = 0 then
      unless row = start f do throw (IO.userError s!"bad start {line}")
      runs := runs+1
    else
      unless i = next && check prev row do
        throw (IO.userError s!"bad step after {repr prev} to {line}")
      ticks := ticks+1
    prev := row
    next := i+1
  IO.println s!"{runs} runs, {ticks} checked steps"
