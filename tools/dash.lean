import Speedrun.DashWitness

open Speedrun.World11.Dash

def main (args : List String) : IO Unit := do
  let (file, flags, roof) ← match args with
    | [file] => pure (file, false, false)
    | ["--flags", file] => pure (file, true, false)
    | ["--roof", file] => pure (file, false, true)
    | _ => throw (IO.userError "expected [--flags|--roof] sample file")
  let mut starts := 0
  let mut label := ""
  let mut prev : Sample := ⟨0, 0, .right⟩
  let mut count := 0
  let mut failures := 0
  let mut index := 0
  let mut reference := 0
  for line in ← IO.FS.lines file do
    let [name, tick, pos, vel, cls] := line.splitOn " " | throw (IO.userError line)
    let some k := tick.toNat? | throw (IO.userError line)
    let some x := pos.toInt? | throw (IO.userError line)
    let some v := vel.toInt? | throw (IO.userError line)
    let kind ← match cls with
      | "right" => pure Kind.right
      | "other" => pure Kind.other
      | "jump" => pure Kind.jump
      | _ => throw (IO.userError line)
    let s : Sample := ⟨x, v, kind⟩
    if name = "reference" then
      let expected := witness k
      unless k = reference && x = expected.x &&
          (k > 32 || (v = expected.v && kind = expected.kind)) do
        throw (IO.userError s!"reference projection differs at {line}")
      reference := reference + 1
    if k = 0 then
      unless x = 10240 && v = 0 do throw (IO.userError line)
      starts := starts + 1
      label := name
    else
      unless label = name && k = index+1 do throw (IO.userError line)
      count := count + 1
      unless Step index prev s do
        IO.println s!"{name} tick {k} {repr prev} → {repr s}"
        failures := failures + 1
    index := k
    prev := s
  IO.println s!"{count} steps, {failures} failures"
  if roof then
    unless starts == 2 && count == 64 && index == 32 do
      throw (IO.userError "incomplete roof samples")
  else if flags then
    unless starts == 136 && count == 4096 + 1443 + 1446 + 2411 + 2412 + 2992 + 1367 + 1393 do
      throw (IO.userError "incomplete flag samples")
  else
    unless reference == 369 do throw (IO.userError "missing reference")
  if failures > 0 then throw (IO.userError "dash check failed")
