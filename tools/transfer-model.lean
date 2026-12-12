import Speedrun.Transfer

open Speedrun Speedrun.World11.Transfer Direction

def rom : IO Unit := do
  for page in (List.range 8).reverse do
    for y in (List.range (if page = 7 then 76 else 256)).reverse do
      IO.println s!"iteration {page} {y} {NES.AreaClear.iteration page y}"
  IO.println s!"routine {NES.AreaClear.routine}"
  IO.println s!"down {timer down 0 0}"
  for x in [:256] do
    for page in [:2] do
      IO.println s!"timer {x} {page} {timer across x page}"
    IO.println s!"delay {x} {delay x}"

def matchesArea (d : Direction) (mode task cols engine x xf y yf v : Nat) (a : Area) : Bool :=
  let state m t c e := (mode,task,cols,engine) == (m,t,c,e)
  let player e height speed := state 3 12 255 e &&
    (x,xf,y*256+yf,v) == (if d == down then 24 else 2616,0,height,speed)
  match a with
  | .initialise => false
  | .screen t c => state 1 t c 0
  | .secondary => state 2 12 255 0
  | .spawn => state 3 12 255 0
  | .unsupported => player 7 8192 0
  | .falling h speed => player 7 h speed
  | .rising h => player 7 (h*256) 0
  | .ready h speed => player 8 h speed

def check (path : String) : IO Unit := do
  let rows ← IO.FS.lines path
  let mut seen : Std.HashSet String := {}
  let mut current := ""
  let mut tick := 0
  let mut wait := 0
  let mut startPhase := 0
  let mut d := down
  let mut vertical := 0
  for row in rows do
    let bad := IO.userError s!"unexpected transfer row {row}"
    let name :: fields := row.splitOn " " | throw bad
    let some [k,m,t,c,e,b,y,yf,v,p,x,xf,page] := fields.mapM String.toNat? | throw bad
    if k == 0 then
      if current != "" || seen.contains name || p > 20 then throw bad
      seen := seen.insert name
      current := name
      d := if name.contains "-vertical-" then down else across
      if d == across && (!name.contains "-horizontal-" || page != 0) then throw bad
      if d == down then vertical := vertical + 1
      wait := delay (timer d x page)
      startPhase := p
    if current != name || k != tick || name == "" then throw bad
    let enabled := if k ≥ wait+2 then k-1 else k
    if p != (startPhase + 21 - enabled % 21) % 21 || b != (wait-k) % 256 then throw bad
    if k ≤ wait+1 then
      let mid := k == wait+1
      if (m,t,c,e) != (if k < wait then 3 else 0, if mid then 0 else 12,
          if mid then 0 else 255, if d == down then 3 else 2) then throw bad
    else
      let a := after d (enabled-wait)
      unless matchesArea d m t c e x xf y yf v a do throw bad
    tick := tick+1
    if k == wait+1+areaTime d then
      current := ""
      tick := 0
  if current != "" || vertical != 293 || seen.size != 882 then
    throw (IO.userError s!"incomplete suite {current}, {vertical}/{seen.size}")
  IO.println s!"checked {rows.size} rows across {vertical} descents and {seen.size-vertical} returns"

def main : List String → IO Unit
  | ["--rom"] => rom
  | [path] => check path
  | _ => throw (IO.userError "expected sample path or --rom")
