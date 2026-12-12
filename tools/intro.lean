import Speedrun.AutoPipe

open Speedrun.Warps.Intro Speedrun.NES

def check (duration i p : Nat) (screen : Screen) (phase timer change x y vx force moving vy absolute adder cap state : Nat) : Bool := Id.run do
  let pipe := duration == 542
  let ticks := i - (if 2 ≤ i then 1 else 0) - (if 501 ≤ i then 1 else 0)
  if phase != (p + 21 - ticks%21)%21 then return false
  let card : IntervalTimer := ⟨p-7,7⟩
  let release := 8 + card.wait 20
  if duration != release + (if pipe then 395 else 19) then return false
  let count :=
    if i < 8 then 0
    else if i < release then (card.advance 20 (i-8)).count
    else ((⟨20,7⟩ : IntervalTimer).advance 20 (ticks+1-release)).count
  if timer != count then return false
  if i < 2 then return screen.modeTask == 0
  if i < 8 then return screen == after false initial (i-1)
  if i < release then return screen == armed
  if !pipe || i < 165 then return screen == after false expired (i-release)
  if i ≤ 499 then
    let walk := Pipe.approach 153
    let pos := if i ≤ 318 then Pipe.approach (i-165) else Pipe.side walk 112 (min (i-318) 23)
    let area := if i < 318 then 0 else if i == 318 then 160 else min 159 (499-i)
    let a := Auto.walk Auto.start (i-165)
    let physics := if i == 165 then adder == 0 && cap == 0 else
      adder == (if i == 166 then 304 else 152) && cap == 12
    return a.x.position.units == (x : Int) && a.v.speed.val == vx && a.v.force.val == force &&
      a.moving.toNat == moving && a.timer == change && a.done == (i == 499) &&
      absolute == vx && physics && state == 0 && pos == x && change == area && screen.engine == 7 &&
      screen.modeTask == (if i == 499 then 0 else 3)
  if i == 500 then return screen.modeTask == 0
  if i < 507 then return screen == after true initial (i-500)
  if i < 525 then return screen == after false expired (i-507)
  let d := Auto.descent (min (i-525) 16)
  return d.y == y && d.v == vy && screen == after false expired (if i == 542 then 19 else 18) &&
    x == 40*256 && y == Pipe.fall (min (i-525) 16)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected intro samples")
  let mut n := 0
  let mut firstPhase := 0
  let mut next := 0
  let mut entries := 0
  for line in ← IO.FS.lines file do
    let label::data := line.splitOn " " | throw (IO.userError line)
    let some [start,duration,elapsed,i,task,sub,columns,engine,phase,timer,change,x,y,
        vx,force,moving,vy,absolute,adder,cap,state] :=
      data.mapM String.toNat? | throw (IO.userError line)
    let delay := if label == "pause" then 64 else 0
    if elapsed == 0 then
      firstPhase := if start == 3812 then 20 else if start == 7769 then 15 else 19
      entries := entries+1
    unless elapsed == next && i == elapsed - min delay (elapsed-200) &&
        check duration i firstPhase ⟨task,sub,columns,engine⟩ phase timer change x y
          vx force moving vy absolute adder cap state do
      throw (IO.userError s!"intro mismatch at {line}")
    next := if elapsed == duration+delay then 0 else elapsed+1
    n := n+1
  unless entries == 21 && next == 0 do throw (IO.userError "incomplete samples")
  IO.println s!"{n} observations matched across {entries} entrances"
