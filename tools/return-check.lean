import Speedrun.ReturnWitness

open Speedrun.World11.Dash

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a return_samples.py output file")
  let mut label := ""
  let mut index := 0
  let mut prev : Sample := ⟨0, 0, .right⟩
  let mut steps := 0
  let mut referenceSteps := 0
  let mut witnessRows := 0
  let mut witnessFailures := 0
  let mut failures := 0
  let mut referenceFailures := 0
  let mut capFailures := 0
  let mut velocityFailures := 0
  let mut displacementFailures := 0
  let mut caseFailures := 0
  let mut failedCurrent := false
  let mut cases := 0
  for line in ← IO.FS.lines file do
    let [name, tick, xStr, vStr, cls, buttons, y, playerState, face, collision, engine,
        timerControl, gameFrame] := line.splitOn " " | throw (IO.userError line)
    let some k := tick.toNat? | throw (IO.userError line)
    let some x := xStr.toInt? | throw (IO.userError line)
    let some v := vStr.toInt? | throw (IO.userError line)
    let kind ← match cls with
      | "right" => pure Kind.right
      | "other" => pure Kind.other
      | "jump" => pure Kind.jump
      | _ => throw (IO.userError line)
    let current : Sample := ⟨x, v, kind⟩
    let isReference := name.endsWith "-reference"
    if name = "happylee-reference" then
      unless k = witnessRows do throw (IO.userError s!"nonconsecutive witness row: {line}")
      let witness := Speedrun.World11.Castle.runUp k
      witnessRows := witnessRows + 1
      unless x - 2576 * 256 = witness.x &&
          (k > 32 || (v = witness.v && kind = witness.kind)) do
        witnessFailures := witnessFailures + 1
        IO.println s!"runUp mismatch tick={k} x={x - 2576 * 256} v={v} kind={cls} witness={repr witness}"
    if k = 0 then
      unless x = 2616 * 256 && v = 0 && kind = .right && name != label do
        throw (IO.userError s!"bad pipe-return root: {line}")
      label := name
      cases := cases + 1
      failedCurrent := false
    else
      unless label = name && k = index + 1 do throw (IO.userError s!"nonconsecutive row: {line}")
      steps := steps + 1
      if isReference then referenceSteps := referenceSteps + 1
      unless Step index prev current do
        failures := failures + 1
        if isReference then referenceFailures := referenceFailures + 1
        if !failedCurrent then
          caseFailures := caseFailures + 1
          failedCurrent := true
        let dx := x - prev.x
        let cap := dx > 640
        let velocity := index < 32 ∧ ¬ update index prev current
        let displacement := index < 32 ∧ dx > max 0 (16 * (v / 256))
        if cap then capFailures := capFailures + 1
        if velocity then velocityFailures := velocityFailures + 1
        if displacement then displacementFailures := displacementFailures + 1
        IO.println (
          s!"{name} tick={k} mask={buttons} dx={dx} y={y} state={playerState} face={face} " ++
          s!"collision={collision} engine={engine} timerControl={timerControl} " ++
          s!"gameFrame={gameFrame} cap={decide cap} velocity={decide velocity} " ++
          s!"displacement={decide displacement} vBefore={prev.v} vAfter={v} " ++
          s!"kindBefore={repr prev.kind} kindAfter={repr kind} xBefore={prev.x} xAfter={x}")
    index := k
    prev := current
  IO.println s!"{steps} steps across {cases} cases, {failures} failures across {caseFailures} cases"
  IO.println s!"reference {referenceSteps} steps, {referenceFailures} failures"
  IO.println s!"HappyLee runUp witness {witnessRows} rows, {witnessFailures} mismatches"
  IO.println (s!"cap failures {capFailures}, velocity failures {velocityFailures}, " ++
    s!"displacement failures {displacementFailures}")
  unless referenceSteps = 469 && witnessRows = 234 do
    throw (IO.userError "missing reference observations")
  if failures > 0 || witnessFailures > 0 then
    throw (IO.userError "return-room differential check found mismatches")
