import Speedrun.ScoreTrace

open Speedrun.Selector BlockWrites

/-- Compare the actual bus address and index against the projected
store. Also check the high byte assumption on the indirect pointer. -/
def admitted (pc op lo hi idx addr : Nat) : Bool :=
  let rom := fun p => if p = pc then op else if p = pc+1 then lo else hi
  match instruction rom pc with
  | .edges [(.store base,_)] =>
    let old := Index.upper (Index.source rom pc) (Index.pre pc false)
    let last := base + min old (Score.largest (Score.mode rom pc))
    base ≤ addr && addr ≤ last && idx < 256 && (pc != 0x8f75 || 6 ≤ idx) &&
      if op = 0x91 then 0x500 + idx ≤ addr && addr < 0x600 + idx
      else addr == base + idx
  | _ => false

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected observation file")
  let mut ordinary := 0
  let mut controls := 0
  let mut errors := 0
  for line in ← IO.FS.lines path do
    let some [accept,pc,op,lo,hi,idx,addr] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"invalid observation {line}")
    if accept > 1 then throw (IO.userError "expected 0 or 1")
    if accept = 1 then ordinary := ordinary+1 else controls := controls+1
    if admitted pc op lo hi idx addr != (accept == 1) then
      IO.eprintln s!"mismatch at PC {pc} with index {idx}, address {addr}"
      errors := errors+1
  if ordinary == 0 || controls != 10 || errors != 0 then
    throw (IO.userError s!"{ordinary} ordinary, {controls} controls, {errors} mismatches")
  IO.println s!"{ordinary} indexed writes admitted, {controls} alias controls rejected"
