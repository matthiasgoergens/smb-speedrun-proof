import Speedrun.IntervalTimer

open Speedrun.NES

/-- Export the executable Lean transition for differential testing. -/
def main : IO Unit := do
  IO.println "reload,enabled,phase,count,next_phase,next_count"
  for reload in [17, 20] do
    for enabled in [false, true] do
      for phase in [:reload + 1] do
        for count in [:7] do
          let timer : IntervalTimer := ⟨phase, count⟩
          let next := if enabled then timer.tick reload else timer
          IO.println s!"{reload},{enabled.toNat},{phase},{count},{next.phase},{next.count}"
