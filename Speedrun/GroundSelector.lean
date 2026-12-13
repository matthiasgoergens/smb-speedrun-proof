import Speedrun.StaleRelease
import Speedrun.FlightSpeed

namespace Speedrun.Warps.Skid
open Selector NES

/-- On a grounded third move allow both direction bits if the
input speed or the adder is small enough. Speed and facing are
taken immediately after horizontal motion. -/
def ResetGround (rom : ROM) (v : Nat → Int) (f : Nat → Nat) :=
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4),
    0 ≤ (velocity s.ram).units ∧ (velocity s.ram).units ≤ 255 ∧
    (s.ram 12 = 3 → (velocity s.ram).units ≤ 247 ∨ (limits s.ram).adder ≤ 448) ∧ (s.ram 12).toNat < 4 ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    motion rom false s reg (fun m _ ↦ decide
      ((velocity m).units = v 3 ∧ (m 0x33).toNat = f 3)) = true

theorem ResetGround.incompatible (code : MotionCode rom) (path : ResetGround rom v f)
    (fast : 704 ≤ v 3) (away : f 3 ≠ 1) : False := by
  obtain ⟨s,reg,buttons,lo,hi,limit,raw,mask,⟨p,h,t,land,table⟩,observed⟩ := path
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [table]
    cases p <;> cases h <;> cases t <;> decide
  rw [motion_facing code false s reg buttons mask cap
    (fun _ w d ↦ decide (w.units = v 3 ∧ d.toNat = f 3)),decide_eq_true_eq] at observed
  obtain ⟨speed,face⟩ := observed
  simp only [nextSpeed,Bool.false_eq_true,false_and,↓reduceIte,table] at speed
  have odd := (increasingFriction _ p h t buttons land lo (by omega)
    (by rw [speed]; omega))
  have dir : s.ram 12 = 1 ∨ s.ram 12 = 3 := by
    have bit : ∀ u : Byte, u.getLsbD 0 = decide (u.toNat % 2 = 1) := by decide
    have low := bit (s.ram 12 &&& s.ram 0x490)
    rw [BitVec.getLsbD_and,mask,odd.2,bit (s.ram 12)] at low
    simp only [decide_true,Bool.and_eq_true,decide_eq_true_eq] at low
    exact (by decide : ∀ d : Byte, d.toNat < 4 → d.toNat % 2 = 1 → d = 1 ∨ d = 3)
      _ raw low.1
  rcases dir with one | both
  · simp [facing,one,write] at face
    omega
  have small : (physics false p h false t).adder ≤ 456 := by
    cases p <;> cases h <;> cases t <;> decide
  have := limit both
  rw [table] at this
  omega

/-- The only ground selector state that could combine opposing
direction bits with the doubled run adder. -/
def OpposedRun (m : RAM) :=
  m 12 = 3 ∧ m 0x45 = 3 ∧ m 0x33 ≠ 3 ∧
    ((m 10 &&& 64) ≠ 0 ∨ m 0x783 ≠ 0)

theorem groundTable (select : Selector.Selector rom) (entry : CPU) (out : RAM)
    (land : entry.ram 0x74e ≠ 0) (ground : entry.ram 0x1d = 0)
    (play : entry.ram 0xe ≠ 7)
    (seen : ∀ post, check rom post 48 0xb51c entry = post out) :
    (∃ p h t, p ≠ Pace.swim ∧ limits out = physics false p h false t) ∧
    (entry.ram 12 = 3 → 448 < (limits out).adder → OpposedRun entry.ram) := by
  let run := entry.ram 12 == entry.ram 0x45 &&
    ((entry.ram 10 &&& 64) != 0 || entry.ram 0x783 != 0)
  let fast := entry.ram 0x703 != 0 || decide (33 ≤ entry.ram 0x700)
  let turn := entry.ram 0x33 != entry.ram 0x45
  have proof := select entry.ram entry.a entry.y entry.zero entry.carry entry.negative land
    run fast turn _ _ _ _ _ (by simp [ground,run]) rfl rfl rfl rfl rfl rfl rfl
  rw [seen] at proof
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq] at proof
  obtain ⟨_,left,right,low,high⟩ := proof
  have table : limits out = physics false (if run then .run else .walk) fast false turn := by
    simp only [limits,left,right,low,high,ite_eq_right play]
    cases run <;> cases fast <;> cases turn <;> rfl
  refine ⟨⟨_,_,_,?_,table⟩,?_⟩
  · split <;> decide
  intro raw big
  rw [table] at big
  have need : run = true ∧ turn = true := by
    revert big
    cases run <;> cases fast <;> cases turn <;> decide
  simp only [run,turn,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,raw] at need
  exact ⟨raw,need.1.1.symm,by rw [need.1.1]; exact need.2,need.1.2⟩

/-- Link only the direction and selected limits between the two calls.
There is no condition on the saved speed, pad filtering or skid. -/
def GroundSelection (rom : ROM) (v : Nat → Int) (f : Nat → Nat) :=
  Selector.Selector rom ∧
  ∃ (entry : CPU) (out : RAM) (s : CPU) (reg : Byte) (buttons : Fin 4),
    entry.ram 0x74e ≠ 0 ∧ entry.ram 0x1d = 0 ∧ entry.ram 0xe ≠ 7 ∧
    (∀ post, check rom post 48 0xb51c entry = post out) ∧
    limits s.ram = limits out ∧ s.ram 12 = entry.ram 12 ∧
    (s.ram 12).toNat < 4 ∧
    0 ≤ (velocity s.ram).units ∧ (velocity s.ram).units ≤ 255 ∧
    (OpposedRun entry.ram → (velocity s.ram).units ≤ 247) ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    motion rom false s reg (fun m _ ↦ decide
      ((velocity m).units = v 3 ∧ (m 0x33).toNat = f 3)) = true

theorem GroundSelection.reset (path : GroundSelection rom v f) : ResetGround rom v f := by
  obtain ⟨select,entry,out,s,reg,b,land,ground,play,seen,table,dir,raw,lo,hi,limit,mask,obs⟩ := path
  obtain ⟨phys,need⟩ := groundTable select entry out land ground play seen
  refine ⟨s,reg,b,lo,hi,?_,raw,mask,by rw [table]; exact phys,obs⟩
  rw [table,dir]
  intro both
  by_cases big : 448 < (limits out).adder
  · exact .inl (limit (need both big))
  exact .inr (by omega)

#print axioms GroundSelection.reset
end Speedrun.Warps.Skid
