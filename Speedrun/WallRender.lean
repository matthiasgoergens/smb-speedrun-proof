import Speedrun.RaisedRender

namespace Speedrun.Warps.Skid.Draw
open ColumnCPU

def inputs := [0xe7,0xe8,0x74e] ++ Raised.Render.fields

abbrev Frame := List Nat × List Nat

/-- World four, area index two, fresh parser and three inactive objects.
Resolve the area ID and read the header before drawing anything. -/
def start (rom : Program) : Option Frame := do
  let ram := seed ([(0x75f,3),(0x760,2)] ++ Raised.Render.fields.map
    (fun p => (p,if 0x730 ≤ p ∧ p ≤ 0x732 then 255 else 0)))
  let a ← State.run rom 50 {pc := 0x9c03, ram}
  let b ← State.run rom 150 (a.jump 0x9c22)
  return (← inputs.mapM (b.read rom),[])

def address (col row : Nat) := 0x500 + 208*(col/16%2) + col%16 + 16*row

/-- No prior block buffer supplied. Every output row must be written. -/
def draw (rom : Program) (col : Nat) (f : Frame) : Option Frame := do
  let a ← State.run rom 2300 {pc := 0x93fc, ram := seed (inputs.zip f.1)}
  let b ← State.run rom 20 (a.jump 0x92db)
  return (← inputs.mapM (b.read rom), ← (List.range 13).mapM
    (fun row => b.read rom (address col row)))

def render (rom : Program) : Nat → Option Frame
  | 0 => start rom
  | n+1 => (render rom n).bind (draw rom n)

theorem next (prev : render rom n = some f) (step : draw rom n f = some g) :
    render rom (n+1) = some g := by
  rw [render,prev]
  exact step

def wall (rom : Program) := (render rom 30).map Prod.snd

end Speedrun.Warps.Skid.Draw
