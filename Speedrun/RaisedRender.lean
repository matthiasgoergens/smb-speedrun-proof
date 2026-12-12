import Speedrun.ColumnCPU

namespace Speedrun.Warps.Raised.Render
open ColumnCPU

/-- Column, page and object cursor state, three live object records,
scenery and loop command counter. Keep the latter even though the
renderer only increments it. -/
def fields := [0x6a0,0x725,0x726,0x727,0x728,0x729,0x72a,0x72b,0x72c,
  0x72d,0x72e,0x72f,0x730,0x731,0x732,0x741,0x742,0x743,0x745]

def addresses := [0x637,0x647,0x618,0x628,0x638,0x648,0x617,0x627]

/-- The second list contains the last writes to the eight monitored
cells, using ColumnCPU.cell's encoding. Zero means no write yet. -/
abbrev Snapshot := List Nat × List Nat

def start : Snapshot :=
  ([16,7,0,6,7,0,0,0,0,0,0,0,255,255,255,3,0,0,0],List.replicate addresses.length 0)

def plant (col : Nat) := [115,122,132,142,152].contains col

/-- Plant allocation scans occupied flags until the first free one.
Use 1 for occupied. Slot 5 denotes five occupied flags. Do not
provide any flags on columns where no scan is expected. -/
def context (col slot : Nat) (cursor : List Nat) : State :=
  let slots := if plant col then
      (List.range (min (slot+1) 5)).map (fun i => (15+i,if i < slot then 1 else 0))
    else []
  let m := seed ([(0xe7,252),(0xe8,163),(0x74e,3),(0x75f,7),(0x760,3)] ++
    fields.zip cursor ++ slots)
  {pc := 0x93fc, ram := m}

def advance (rom : Program) (col slot : Nat) (s : Snapshot) : Option Snapshot := do
  let a ← State.run rom 2300 (context col slot s.1)
  let b ← State.run rom 20 (a.jump 0x92db)
  let next ← fields.mapM (b.read rom)
  let out := List.zipWith (fun addr old =>
    let v := cell b.ram addr
    if v == 0 then old else v) addresses s.2
  return (next,out)

def journey (rom : Program) (slots : Nat → Fin 6) : Nat → Option Snapshot
  | 0 => some start
  | n+1 => do
    let s ← journey rom slots n
    advance rom (112+n) (if plant (112+n) then (slots (112+n)).val else 0) s

theorem next {rom : Program} {slots : Nat → Fin 6}
    (prev : journey rom slots n = some s)
    (checked : ∀ i : Fin 6, advance rom (112+n) (if plant (112+n) then i.val else 0) s =
      some t) : journey rom slots (n+1) = some t := by
  rw [journey,prev]
  exact checked (slots (112+n))

def tiles (rom : Program) (slots : Nat → Fin 6) :=
  (journey rom slots 41).map Prod.snd

end Speedrun.Warps.Raised.Render
