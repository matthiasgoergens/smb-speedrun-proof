import Speedrun.Intro

open Speedrun.Warps.Intro Speedrun.NES

/-- Check the actual projection used in the proof against the CSV
from check_boot.py. Skip partially initialised frames inside a clear. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected cold-start report")
  let mut name := ""
  let mut frame := 0
  let mut load := 0
  let mut launches := 0
  let mut controls := 0
  let mut matchesFound := 0
  let mut runs := 0
  for line in (← IO.FS.lines file).toList.drop 1 do
    let label::f::_::_::event::fields := line.splitOn "," | throw (IO.userError line)
    if name != label then
      unless name == "" || frame == 280 do throw (IO.userError name)
      name := label
      frame := 0
      runs := runs+1
      load := 0
    frame := frame+1
    unless f.toNat? == some frame do throw (IO.userError line)
    if event == "load" then
      load := frame
      launches := launches+1
    if event == "control" then controls := controls+1
    let title := 6 ≤ frame && frame ≤ 31
    unless title || (load > 0 && load+2 ≤ frame) do continue
    let arm := load+8
    let initialPhase := (21 - ((load+2)%21)) % 21
    let timer : IntervalTimer := ⟨initialPhase,7⟩
    let release := arm + timer.wait 20
    if !title && release + 19 < frame then continue
    let some [mode,task,screen,phase,count,engine,columns] :=
      (fields.take 7).mapM String.toNat? | throw (IO.userError line)
    let expected :=
      if title then after true initial (frame-5)
      else if frame < arm then after false initial (frame-load-1)
      else if frame < release then armed
      else after false expired (frame-release)
    let clock :=
      if title then (⟨0,0⟩ : IntervalTimer).advance 20 (frame-5)
      else if frame < arm then (⟨0,0⟩ : IntervalTimer).advance 20 (frame-6)
      else if frame < release then timer.advance 20 (frame-arm)
      else (⟨20,7⟩ : IntervalTimer).advance 20 (frame-release)
    unless mode == (if title then 0 else 1) &&
        expected == ⟨task,screen,columns,engine⟩ && clock == ⟨phase,count⟩ &&
        (title || ((event == "control") == (frame == release + 19))) do
      throw (IO.userError s!"screen or clock mismatch at {line}")
    matchesFound := matchesFound+1
  unless runs == 692 && launches == 115 && controls == launches && frame == 280 do
    throw (IO.userError "incomplete cold-start sweep")
  IO.println s!"{matchesFound} states matched over {runs} starts and {controls} entries"
