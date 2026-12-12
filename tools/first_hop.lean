import Speedrun.FirstHop

open Speedrun.Warps Speedrun.Warps.FirstHop

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected enemy traces")
  let mut count := 0
  let mut frac := 0
  let first := Draw.draw 17759
  let delayed := Draw.draw 17760
  for line in ← IO.FS.lines file do
    let some [spawn,i,x,y,sub,word,range,counter] :=
      (line.splitOn " ").mapM String.toNat? | throw (IO.userError line)
    let draw := if count < 77 then first else delayed
    if i == 0 then frac := sub
    unless spawn == 17755+count/77 && i == count%77 && counter == 32+i &&
        (i != 4 || word == draw) && (i < 4 || range == extent draw) &&
        x == enemyX draw i && y == enemyY frac i &&
        (i < 31 || sub == (hop frac (i-31)).1 % 256) do
      throw (IO.userError s!"mismatch at {line}")
    count := count+1
  unless count == 154 do throw (IO.userError "incomplete trace")
  IO.println s!"{count} enemy states match, draws {first} and {delayed}"
