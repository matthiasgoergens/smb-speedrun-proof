import Speedrun.Selector
import Speedrun.Offsets

namespace Speedrun.Warps.PipeWindow
open Selector

/-- Underground 4-2, enemy stream $A105, cursor 15, page 5.
The inclusive right edge is 255 pixels beyond the camera origin. -/
def arrival (s : CPU) (edge : Nat) :=
  let t := ((s.store 0xe9 5).store 0xea 0xa1).store 0x739 15
  let u := (t.store 0x73a 5).store 0x75f 3
  let v := u.store 0x71b (BitVec.ofNat 8 ((edge+255)/256))
  let w := v.store 0x71d (BitVec.ofNat 8 (edge+255))
  (w.store 0x750 47).store 0x751 0

/-- The transfer join sees the new destination on the ordinary pipe route. -/
def changed (rom : ROM) (s : CPU) (edge slot : Nat) :=
  execute rom (.before 0xc24d)
    (fun t ↦ t.ram 0x750 == 66 && t.ram 0x751 == 8) 70 0xc144
    (arrival s edge) (BitVec.ofNat 8 slot) []


def Crosses (rom : ROM) : Prop :=
  ∀ (s : CPU) (edge slot : Nat), 1217 ≤ edge → edge ≤ 1219 → slot < 6 →
    changed rom s edge slot = true

/-- At the last safe pixel the parser takes the fallback instead. -/
def Waits (rom : ROM) : Prop :=
  ∀ (s : CPU) (slot : Nat), slot < 6 →
    execute rom (.before 0xc216)
      (fun t ↦ t.ram 0x750 == 47 && t.ram 0x751 == 0) 70 0xc144
      (arrival s 1216) (BitVec.ofNat 8 slot) [] = true

/-- Assume that a first crossing gets a parser call on this record
before the destination is used, and that a transfer cannot be undone.
All other updates may skip the parser entirely. -/
inductive Retained (rom : ROM) : Nat → Prop where
  | load : Retained rom 0
  | step (prev : Retained rom a) (scroll : b ≤ a+3)
      (check : a ≤ 1216 → 1216 < b →
        ∃ s slot, slot < 6 ∧ changed rom s b slot = false) : Retained rom b

theorem bound (code : Crosses rom) (path : Retained rom edge) : edge ≤ 1216 := by
  induction path with
  | load => decide
  | @step a b _ scroll check ih =>
    apply Nat.le_of_not_lt
    intro over
    obtain ⟨s,i,slot,no⟩ := check ih over
    rw [code s b i (by omega) (by omega) slot] at no
    contradiction

theorem build (code : Crosses rom) (path : Retained rom edge)
    (moves : Offsets.Lead x t lead)
    (entry : x (t+6)/256 ≤ (edge : Int) + max 112 lead) : Offsets.Build x t := by
  have := bound code path
  exact .camera lead moves (by omega)

end Speedrun.Warps.PipeWindow
#print axioms Speedrun.Warps.PipeWindow.build
