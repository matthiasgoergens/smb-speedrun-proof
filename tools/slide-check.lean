import Speedrun.Slide

open Speedrun.World11.Castle Slide

instance (s t : Hop) : Decidable (Stride s t) := by
  unfold Stride
  infer_instance

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected slide trace")
  let mut seen : Std.HashSet String := {}
  let mut current := ""
  let mut tick := 0
  let mut phase := 0
  let mut high := false
  let mut slides := 0
  let mut expected := grab 0 0
  let mut release := 0
  let mut fraction := 0
  let mut prev : Hop := ⟨0,0⟩
  let rows ← IO.FS.lines path
  for row in rows do
    let err := IO.userError s!"unexpected slide row {row}"
    let name :: fields := row.splitOn " " | throw err
    let some [k,e,s,y,yf,f,fd,id5,task,x,xf,p,_,_,_,timer,v,w] :=
      fields.mapM String.toNat? | throw err
    if k == 0 then
      if current != "" || seen.contains name || p > 20 then throw err
      current := name
      seen := seen.insert name
      phase := p
      high := y < 162
      if high then slides := slides+1
      -- The sampler verifies the pre-grab flag height and dummy byte.
      expected := grab (y*256+yf) 0
      release := 0
      fraction := xf
    else if !expected.released then
      expected := step expected
      if expected.released then release := k
    if k != tick || name == "" || current != name || (task != 0 && task != 2) ||
        p != (phase+21-k%21)%21 || id5 != 48 ||
        e != (if expected.released then 5 else 4) || f*256+fd != expected.flag then throw err
    if !expected.released || k == release then
      if s != 3 || y*256+yf != expected.player || (x,xf,v,w) != (3161,fraction,0,0) ||
          task != 0 || timer != (if k == 0 then 24 else 0) then throw err
    if high && expected.released then
      let n := k-release
      if n > 0 && n ≤ 25 then
        if (x,xf,v,w) != (if n == 25 then 3179 else 3175,fraction,0,0) ||
            timer != (if n == 25 then 24 else 25-n) || task != 0 then throw err
        prev := ⟨x*256+xf,0⟩
      if n > 25 then
        -- Reconstruct the pre-push position and speed on the door tick.
        let pos : Int := x*256+xf + (if task == 2 then 256 else 0)
        let speed : Int := if task == 2 then (pos-prev.x)/16 else v
        let t : Hop := ⟨pos, speed*256+w⟩
        unless decide (Stride prev t) && pos == prev.x+16*speed &&
            (task == 2) == (pos >= 3267*256) do throw err
        prev := t
    tick := k+1
    if task == 2 then
      if !expected.released || (high && (release < 61 || k-release < 71)) then throw err
      current := ""
      tick := 0
  if current != "" || slides != 1345 || seen.size != 1349 then
    throw (IO.userError s!"incomplete slide suite {current}, {slides}/{seen.size}")
  IO.println s!"checked {rows.size} rows, {slides} slides and {seen.size-slides} immediate grabs"
