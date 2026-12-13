import Speedrun.RecoveryCPU
import Speedrun.SelectorSpec

namespace Speedrun.Warps.Skid
open Selector NES

/-- At the selector entry the facing byte matches the movement direction.
Only the four table bytes must survive to the airborne horizontal call.
The saved speed and running flag are unconstrained. -/
def Matched (rom : ROM) (w : Int) :=
  ∃ (entry : CPU) (out : RAM) (s : CPU) (reg : Byte) (buttons : Fin 4),
    entry.ram 0x74e ≠ 0 ∧ entry.ram 0x33 = entry.ram 0x45 ∧
    (∀ post, check rom post 48 0xb51c entry = post out) ∧
    limits s.ram = limits out ∧
    0 ≤ (velocity s.ram).units ∧ (velocity s.ram).units ≤ 255 ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    motion rom true s reg (fun r _ ↦ decide ((velocity r).units = w)) = true

private theorem selected (select : Selector.Selector rom) (entry : CPU)
    (land : entry.ram 0x74e ≠ 0) (same : entry.ram 0x33 = entry.ram 0x45)
    (seen : ∀ post, check rom post 48 0xb51c entry = post out) :
    -48 ≤ signedByte (limits out).left ∧ signedByte (limits out).left < 0 ∧
      0 < signedByte (limits out).right ∧ signedByte (limits out).right ≤ 48 ∧
      (limits out).adder ≤ 228 := by
  have h := select entry.ram entry.a entry.y entry.zero entry.carry entry.negative land
    _ _ false _ _ _ _ _ rfl rfl (by simp [same]) rfl rfl rfl rfl rfl
  rw [seen] at h
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨_,left,right,lo,hi⟩ := h
  simp only [limits,left,right,lo,hi,Bool.false_eq_true,↓reduceIte]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals repeat' split
  all_goals decide

theorem releaseCap (movement : MotionCode rom) (s : CPU) (reg : Byte) (buttons : Fin 4)
    (lo : 0 ≤ (velocity s.ram).units) (hi : (velocity s.ram).units ≤ 255)
    (filter : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (observed : motion rom true s reg (fun r _ ↦ decide ((velocity r).units = w)) = true)
    (bound : limit ≤ (416 : Nat))
    (bounds : -48 ≤ signedByte (limits s.ram).left ∧ signedByte (limits s.ram).left < 0 ∧
      0 < signedByte (limits s.ram).right ∧ signedByte (limits s.ram).right ≤ 48 ∧
      (limits s.ram).adder ≤ limit) : w ≤ 255 + limit := by
  obtain ⟨left,neg,pos,right,adder⟩ := bounds
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    unfold signedByte at pos
    split at pos <;> omega
  rw [motion_result movement true s reg buttons filter cap
    (fun _ u ↦ decide (u.units = w)),decide_eq_true_eq] at observed
  rw [← observed]
  have step (add : Bool) :
      ((velocity s.ram).adjust (limits s.ram) add).units ≤ 255 + limit := by
    have exactStep := (velocity s.ram).adjust_exact (limits s.ram) add
      (by unfold Velocity.units at lo hi; omega) ⟨left,neg⟩ ⟨pos,right⟩ (by omega)
    cases add <;> simp only [Velocity.units, Bool.false_eq_true, ↓reduceIte] at exactStep ⊢
    all_goals unfold Velocity.units at lo hi; omega
  unfold nextSpeed Velocity.friction
  repeat' split
  all_goals first | apply step | omega

theorem Matched.slow (movement : MotionCode rom) (select : Selector.Selector rom)
    (h : Matched rom w) : w ≤ 483 := by
  obtain ⟨entry,out,s,reg,buttons,land,same,seen,table,lo,hi,filter,observed⟩ := h
  have bounds := selected select entry land same seen
  rw [← table] at bounds
  exact releaseCap movement s reg buttons lo hi filter observed (by decide : (228 : Nat) ≤ 416) bounds

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.Matched.slow
