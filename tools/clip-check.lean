import Speedrun.SelectorChain

open Speedrun.World11.Accel Speedrun.Selector Speedrun.NES

/-- Re-evaluate each distinct horizontal move. Frequencies count
shared prefixes once per sequence and are not independent samples. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected clip_sweep.py --steps output")
  let rows ← IO.FS.lines path
  let mut total := 0
  for row in rows do
    let bad := IO.userError s!"invalid transition {row}"
    let some [count,x,v,face,moving,hot,timer,state,ab,spring,collision,pad,
              y,w,newFace,newMoving,newHot,newTimer,newState] :=
      (row.splitOn " ").mapM String.toInt? | throw bad
    if count ≤ 0 || spring != 0 || collision != 3 || pad < 0 || pad > 255 ||
        state < 0 || state > 2 || newState < 0 || newState > 2 then throw bad
    let i := readInput fun a => BitVec.ofNat 8 (match a with
      | 0x6fc => pad.toNat
      | 0x1d => state.toNat
      | 0x0d => ab.toNat
      | _ => 0)
    let s : Frame := ⟨x,⟨Velocity.wrap (v/256),Velocity.wrap v⟩,face.toNat,
      moving.toNat,hot.toNat,timer.toNat,state != 0⟩
    if s.velocity.units != v || v < -10240 || v > 10495 ||
        (v ≥ 256 && moving != 1) || i.air != (state != 0 || newState != 0) then throw bad
    let t := s.next i
    let got : List Int := [t.x,t.velocity.units,t.face,t.moving,t.running,t.timer]
    if got != [y,w,newFace,newMoving,newHot,newTimer] then
      throw (IO.userError s!"{row} predicted {got}")
    total := total + count.toNat
  if total != 2*65536*15 then throw (IO.userError s!"unexpected transition count {total}")
  IO.println s!"{rows.size} distinct transitions matched across {total} observations"
