import Speedrun.MaskSpan
import Speedrun.SecondReset

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel

/-- The next movement carries the wall's speed byte. Allow a
different force, either direction button, either movement path,
and any ordinary land table. A later reset is harmless. -/
def Reply (rom : ROM) (ps : List Nat) (out : RAM) (w : Int) :=
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4) (air : Bool),
    MaskSpan.Span ps (out 0x490) (s.ram 0x490) ∧ s.ram 0x57 = out 0x57 ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    motion rom air s reg (fun m _ ↦ decide ((velocity m).units = w ∨ w ≤ 255)) = true

theorem Reply.slow (code : MotionCode rom) (audit : MaskSpan.Audit ps)
    (reply : Reply rom ps out w) (blocked : out 0x490 &&& 1 = 0) (zero : out 0x57 = 0) :
    w ≤ 255 := by
  obtain ⟨s,reg,buttons,air,span,carry,filter,⟨p,h,t,_,table⟩,run⟩ := reply
  have clear := span.keep audit blocked
  have even : buttons.val % 2 = 0 := by
    rw [← filter]
    have bit (a b : Byte) (no : b &&& 1 = 0) : (a &&& b).toNat % 2 = 0 := by
      have eq : (a &&& b) &&& 1 = 0 := by
        rw [BitVec.and_assoc,no]
        exact BitVec.and_zero
      exact (by decide +kernel : ∀ u : Byte, u &&& 1 = 0 → u.toNat % 2 = 0) _ eq
    exact bit _ _ clear
  have bound : 0 ≤ (velocity s.ram).units ∧ (velocity s.ram).units ≤ 255 := by
    simp only [velocity,Velocity.units,signedByte,carry,zero,BitVec.val_toFin,
      show (0:Byte).toNat = 0 by rfl]
    omega
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [table]
    cases p <;> cases h <;> cases t <;> decide
  rw [motion_result code air s reg buttons filter cap
    (fun _ v ↦ decide (v.units = w ∨ w ≤ 255)),decide_eq_true_eq] at run
  have next : (nextSpeed s.ram air buttons).units ≤ 255 := by
    unfold nextSpeed
    split
    · exact bound.2
    rw [table]
    exact rest_brake _ _ _ _ _ even bound.1 bound.2
  omega

/-- From a final drift push to raw motion on recovery move one.
Only the speed byte and the two mask observations are linked.
A skid may clear the force as well. -/
def FromPush (rom : ROM) (ps : List Nat) (w : Int) :=
  ∃ (t : CPU) (out : RAM) (s : CPU) (reg : Byte) (buttons : Fin 4) (air : Bool),
    -40 ≤ signedByte (velocity t.ram).speed ∧ (velocity t.ram).units ≤ 255 ∧
    (∀ post, check rom post 36 0xdf4b (t.store 0 2) = post out) ∧
    MaskSpan.Span ps (out 0x490) (s.ram 0x490) ∧ s.ram 0x57 = out 0x57 ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    motion rom air s reg (fun m _ ↦ decide ((velocity m).units = w)) = true

theorem FromPush.forward (code : MotionCode rom) (wall : ImpedeBlock rom)
    (audit : MaskSpan.Audit ps) (push : FromPush rom ps w) : 0 ≤ w := by
  obtain ⟨t,out,s,reg,buttons,air,range,slow,exit,span,carry,filter,⟨p,h,k,_,table⟩,run⟩ := push
  have reset := left_push wall t range slow (fun _ v _ ↦ decide (0 ≤ v ∧ v ≤ 255))
  rw [exit,decide_eq_decide] at reset
  have zero : s.ram 0x57 = 0 := by
    have small := reset.mpr (by omega)
    simp only [velocity,Velocity.units,signedByte,BitVec.val_toFin] at small
    rw [carry,← BitVec.toNat_inj]
    change _ = 0
    by_cases h : (out 0x57).toNat < 128 <;> simp only [h,↓reduceIte] at small <;> omega
  have blocked : out 0x490 &&& 2 = 0 := by
    have test := exit (fun m ↦ (m 0x490 &&& 2) == 0)
    rw [wall] at test
    have clear (m : RAM) : (blockSide m 2 0x490 &&& 2 == 0) = true := by
      unfold blockSide mask
      change (((253 : Byte) &&& m 0x490) &&& 2 == 0) = true
      generalize m 0x490 = b
      revert b
      decide +kernel
    simp only [show (t.store 0 2).ram 0 = 2 by rfl,
      show inv (equal ((2:Byte)-1) 0) = true by simp [inv,equal],choose,↓reduceIte,
      clear,ite_self] at test
    exact eq_of_beq test.symm
  have noLeft := span.keep audit blocked
  have right : buttons.val = 0 ∨ buttons.val = 1 := by
    have bits : ((s.ram 12 &&& s.ram 0x490) &&& 2) = 0 := by
      rw [BitVec.and_assoc,noLeft]
      exact BitVec.and_zero
    have := (by decide +kernel : ∀ u : Byte, u &&& 2 = 0 → u.toNat < 4 →
      u.toNat = 0 ∨ u.toNat = 1) _ bits (by omega)
    omega
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [table]
    cases p <;> cases h <;> cases k <;> decide
  rw [motion_result code air s reg buttons filter cap
    (fun _ v ↦ decide (v.units = w)),decide_eq_true_eq] at run
  rw [← run]
  have byte : (velocity s.ram).speed.val = 0 := by simp [velocity,zero]
  have start : 0 ≤ (velocity s.ram).units := by simp [Velocity.units,signedByte,byte]
  unfold nextSpeed
  split
  · exact start
  rw [table]
  rcases right with idle | right
  · simpa [Velocity.friction,idle,byte] using start
  simp only [Velocity.friction,right,Nat.one_ne_zero,↓reduceIte,show (1:Nat) % 2 = 1 by decide,decide_true]
  have exactStep := (velocity s.ram).adjust_exact (physics false p h false k) true
    (by simp [signedByte,byte]) (by cases p <;> cases h <;> cases k <;> decide)
    (by cases p <;> cases h <;> cases k <;> decide) (by cases p <;> cases h <;> cases k <;> decide)
  have pos : 0 < signedByte (physics false p h false k).right :=
    (physics_limits false p h false k).2.2.1
  simp only [Velocity.units,↓reduceIte] at exactStep ⊢
  unfold Velocity.units at start
  omega

/-- Record the return RAM from the collision after movement one.
No restriction on the controller commands in movement two. -/
def LinkedWall (rom : ROM) (ps : List Nat) (x : Nat → Int) (b : Nat)
    (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) :=
  ∃ (t : CPU) (out : RAM),
    (0 ≤ (velocity t.ram).units ∨ FromPush rom ps (velocity t.ram).units) ∧
    Call rom 0 (x b) (coord t.ram) (v 0) (velocity t.ram).units (f 0) (f 1) (air 0) ∧
    (∀ post, check rom post 36 0xdf4b (t.store 0 1) = post out) ∧
    coord out = x (b+1) ∧ (velocity out).units = v 1 ∧ Reply rom ps out (v 2)

theorem LinkedWall.block (code : MotionCode rom) (wall : ImpedeBlock rom)
    (audit : MaskSpan.Audit ps) (hit : LinkedWall rom ps x b v f air) :
    FirstWall rom x b v f air ∧ v 2 ≤ 255 := by
  obtain ⟨t,out,forward,move,exit,pos,speed,reply⟩ := hit
  have forward := forward.elim id (FromPush.forward code wall audit)
  have result := right_wall wall t (fun _ u stop ↦ decide (0 ≤ u ∧ u ≤ 255) && stop)
  rw [exit] at result
  simp only [ite_eq_right (Int.not_lt.mpr forward)] at result
  have yes : decide (0 ≤ (velocity t.ram).units % 256 ∧ (velocity t.ram).units % 256 ≤ 255) =
      true := decide_eq_true (by omega)
  rw [yes] at result
  simp only [Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at result
  have zero : out 0x57 = 0 := by
    have small := result.1
    simp only [velocity,Velocity.units,signedByte,BitVec.val_toFin] at small
    rw [← BitVec.toNat_inj]
    change _ = 0
    by_cases h : (out 0x57).toNat < 128 <;> simp only [h,↓reduceIte] at small <;> omega
  refine ⟨⟨t,forward,move,?_⟩,reply.slow code audit result.2 zero⟩
  rw [exit]
  exact decide_eq_true ⟨pos,speed⟩

/-- The displacement cost of the first wall requires a positive
speed byte on movement two. Carrying the collision mask forbids it. -/
theorem noLinkedWall (code : MotionCode rom) (wall : ImpedeBlock rom)
    (audit : MaskSpan.Audit ps) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) : ¬ LinkedWall rom ps x b v f air := by
  intro hit
  obtain ⟨first,slow⟩ := hit.block code wall audit
  have := (firstWall code wall room short endpt candidate opening seq first).1
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.Reply.slow
#print axioms Speedrun.Warps.Skid.noLinkedWall
