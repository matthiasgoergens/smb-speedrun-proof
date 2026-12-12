import Speedrun.RaisedWall

open Speedrun.NES

/-- Reconstruct a witness for the relaxed friction and wall cases from
each distinct QuickNES prefix. The adder and limits come from RAM. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected --first --steps file")
  let rows ← IO.FS.lines path
  let mut counts := Array.replicate 6 0
  for row in rows do
    let bad := IO.userError s!"invalid move {row}"
    let some [count,k,x,v,mask,state,ab,pad,adder,left,right,y,w,nextMask,after,height] :=
      (row.splitOn " ").mapM String.toInt? | throw bad
    if count ≤ 0 || k < 1 || k > 5 || v < -10240 || v > 10495 then throw bad
    if state < 0 || state > 2 || after < 1 || after > 2 || pad < 0 || pad > 255 ||
        ab < 0 || ab > 255 || mask < 0 || mask > 3 || nextMask < 0 || nextMask > 3 then
      throw bad
    let air := state != 0 || (pad ≥ 128 && ab < 128)
    if air != (state != 0 || after == 1) then throw bad
    if k == 1 && (x < 2419*256 || x ≥ 2423*256 || v > 255) then throw bad
    if k == 2 && (w > 255 || (v < 0 && !air)) then throw bad
    if k ≥ 4 && !air then throw bad
    let p := if right == 40 then Pace.run else Pace.walk
    let ph := physics false p (adder == 208 || adder == 416) false (adder ≥ 304)
    if ph.adder != adder.toNat || ph.left.val != left.toNat || ph.right.val != right.toNat then
      throw bad
    if air && 256 ≤ v && v < 6400 && p != .walk then throw bad
    let u : Velocity := ⟨Velocity.wrap (v/256),Velocity.wrap v⟩
    let m : Fin 4 := ⟨(mask.toNat &&& pad.toNat) % 4, by omega⟩
    let possible := if air && pad % 4 == 0 then [v] else
      (if air then [u] else [u,⟨0,0⟩]).map fun b => (b.friction ph m).units
    unless possible.any (fun z =>
      let pre := x + 16*(z/256)
      if pre < 2419*256 then y == pre && w == z
      else if z < 0 then y == pre && w == z && nextMask%2 == 0
      else y == pre-256 && w == z%256 && nextMask%2 == 0) do
      throw (IO.userError s!"{row} predicted speeds {possible}, state {after}, Y {height}")
    counts := counts.modify k.toNat (· + count.toNat)
  for k in [1:6] do
    if counts[k]! != 2*16^k then throw (IO.userError s!"unexpected counts {counts}")
  IO.println s!"{rows.size} distinct transitions matched, prefix counts {counts}"
