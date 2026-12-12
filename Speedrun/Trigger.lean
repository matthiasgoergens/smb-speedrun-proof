import Speedrun.ColumnCPU
import Speedrun.WarpRecord

namespace Speedrun.Warps.Trigger
open ColumnCPU

/-- Start just after the vertical position check. No difficulty
setting, initial enemy ID or live flag is supplied. Any read of
an unspecified cell stops the interpreter. -/
def start (ptr i slot : Nat) : State :=
  { pc := 0xc1e5, x := slot, y := i,
    ram := seed [(0xe9,ptr%256),(0xea,ptr/256),(0x739,i),(8,slot)] }

/-- Measure the cursor at the outer return after both nested calls,
including the inline jump table that consumes a return address. -/
def spawn (rom : Program) (ptr i slot : Nat) : Option Nat := do
  let s ← State.run rom 48 (start ptr i slot)
  guard (s.pc == 0xc26b && s.x == slot && cell s.ram (15+slot) == 2 &&
    cell s.ram (22+slot) == 53 && cell s.ram 0x73b == 1)
  guard (cell s.ram 0x6d6 == 0 && cell s.ram (30+slot) == 1)
  guard ((List.range 6).all (fun j => j == slot ||
    (cell s.ram (15+j) == 0 && cell s.ram (22+j) == 0)))
  let cursor := cell s.ram 0x739
  guard (cursor > 0)
  return cursor-1

/-- Keep the skip branch. At any candidate spawn require the full
handler to reach the same offset for every possible slot. Fail
closed with a zero stride on any disagreement or interpreter error. -/
def reader (rom : Program) (ptr : Nat) (skip : WarpRecord.Reader) : WarpRecord.Reader :=
  fun i => match skip i with
  | some (k,true) =>
    if (List.finRange 6).all (fun slot => spawn rom ptr i slot.val == some ((i+k)%256))
    then some (k,true) else some (0,false)
  | other => other

theorem agrees (h : reader rom ptr skip i = some (k,true)) (slot : Fin 6) :
    skip i = some (k,true) ∧ spawn rom ptr i slot.val = some ((i+k)%256) := by
  unfold reader at h
  split at h
  · split at h
    · rename_i ok
      simp at h
      subst k
      exact ⟨by assumption,eq_of_beq (List.all_eq_true.mp ok slot (by simp))⟩
    simp at h
  · grind

end Speedrun.Warps.Trigger
#print axioms Speedrun.Warps.Trigger.agrees
