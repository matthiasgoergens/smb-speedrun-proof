import Speedrun.FrictionBlock

namespace Speedrun.Selector
open NES

def velocity (m : RAM) : Velocity := ⟨(m 0x57).toFin,(m 0x705).toFin⟩

def limits (m : RAM) : Physics :=
  ⟨(m 0x450).toFin, (m 0x456).toFin, 256 * (m 0x701).toNat + (m 0x702).toNat⟩

def clipped (m : RAM) (add : Bool) : Velocity :=
  let (raw,low) := updateBytes m add
  let high := if add then
      if (raw - m 0x456).msb then raw else m 0x456
    else
      if (raw - m 0x450).msb then m 0x450 else raw
  ⟨high.toFin,low.toFin⟩

private theorem difference (a b : Byte) :
    (a-b).msb = true ↔ 128 ≤ Velocity.difference a.toFin b.toFin := by
  simp only [Velocity.difference,Velocity.wrap,BitVec.msb_eq_decide,decide_eq_true_eq,
    BitVec.toNat_sub,BitVec.val_toFin]
  omega

private theorem add_bytes (m : RAM) (add : Bool) :
    let v := velocity m
    let p := limits m
    let sign : Int := if add then 1 else -1
    let low := (v.force.val : Int) + sign * (p.adder % 256 : Nat)
    let high := (v.speed.val : Int) + sign * (p.adder / 256 : Nat) + low / 256
    (updateBytes m add).1.toFin = Velocity.wrap high ∧
    (updateBytes m add).2.toFin = Velocity.wrap low := by
  have lo : (limits m).adder % 256 = (m 0x702).toNat := by unfold limits; dsimp; omega
  have hi : (limits m).adder / 256 = (m 0x701).toNat := by unfold limits; dsimp; omega
  have bit (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  cases add <;> simp only [lo,hi,updateBytes,arithmetic,velocity,Velocity.wrap,
    Bool.false_eq_true,↓reduceIte, Bool.not_true,Bool.not_false,bit,decide_eq_true_eq,
    Int.one_mul,Int.neg_mul, Fin.ext_iff, BitVec.val_toFin,BitVec.toNat_ofNat]
  all_goals split <;> omega

theorem clipped_eq (m : RAM) (add : Bool) :
    clipped m add = (velocity m).adjust (limits m) add := by
  obtain ⟨hi,lo⟩ := add_bytes m add
  simp only [clipped,Velocity.adjust,difference,← hi,← lo]
  cases add <;> simp only [limits,Bool.false_eq_true,↓reduceIte]
  all_goals grind

def magnitude (a : Byte) : Byte := BitVec.ofNat 8 (signedByte a.toFin).natAbs

def saveVelocity (m : RAM) (v : Velocity) : RAM :=
  write (write (write m 0x705 ⟨v.force⟩) 0x57 ⟨v.speed⟩) 0x700 (magnitude ⟨v.speed⟩)

private theorem magnitude_byte (a : Byte) :
    (if inv (a - 0).msb then a else (arithmetic (a ^^^ 255) 1 true false).1)
      = magnitude a := by
  revert a
  decide +kernel

private theorem finish (m : RAM) (a : Byte) (post : RAM → Bool) :
    saveMagnitude m a post = post (write m 0x700 (magnitude a)) := by
  rw [← magnitude_byte]
  unfold saveMagnitude choose
  split <;> rfl

private theorem overwrite (m : RAM) (i : Nat) (a b : Byte) :
    write (write m i a) i b = write m i b := by
  funext j
  unfold write
  split <;> simp_all

private theorem adjusted (m : RAM) (add : Bool) (post : RAM → Bool)
    (positive : (m 0x456).toNat < 128) :
    adjustTree m add post = post (saveVelocity m ((velocity m).adjust (limits m) add)) := by
  have cap : magnitude (m 0x456) = m 0x456 := by
    simp [magnitude,signedByte,positive]
  rw [← clipped_eq]
  cases add <;> simp only [adjustTree,clipped,choose,finish,inv,Bool.not_eq_true',
    Bool.false_eq_true,↓reduceIte,saveVelocity,overwrite]
  all_goals cases h : ((updateBytes m _).1 - m _).msb <;> simp [cap]

private theorem idle (m : RAM) (rest : m 0x57 = 0) :
    write m 0x700 (m 0x57) = saveVelocity m (velocity m) := by
  have same (j : Nat) : write m j (m j) = m := by
    funext k
    unfold write
    split <;> simp_all
  unfold saveVelocity velocity
  simp only [BitVec.ofFin_toFin,same]
  rw [rest]
  rfl

/-- The effective mask includes the collision filter. This equality
covers the entire RAM image at return, including untouched addresses. -/
theorem friction_model {rom : ROM} (code : FrictionBlock rom)
    (s : CPU) (buttons : Fin 4) (post : RAM → Bool)
    (filtered : (s.a &&& s.ram 0x490).toNat = buttons.val)
    (positive : (s.ram 0x456).toNat < 128) :
    check rom post 40 0xb5cc s =
      post (saveVelocity s.ram ((velocity s.ram).friction (limits s.ram) buttons)) := by
  have zero : (s.a &&& s.ram 0x490 == 0) = (buttons.val == 0) := by
    rw [Bool.eq_iff_iff]
    simp [← BitVec.toNat_inj,filtered]
  have bit : (s.a &&& s.ram 0x490).getLsbD 0 = decide (buttons.val % 2 = 1) := by
    rw [← filtered]
    generalize s.a &&& s.ram 0x490 = v
    revert v
    decide +kernel
  have sign : (s.ram 0x57).msb = decide (128 ≤ (velocity s.ram).speed.val) := by
    rw [BitVec.msb_eq_decide]; rfl
  have stop : (s.ram 0x57 == 0) = ((velocity s.ram).speed.val == 0) := by
    rw [Bool.eq_iff_iff]
    simp [velocity,← BitVec.toNat_inj]
  rw [code]
  simp only [adjusted _ _ _ positive,choose,inv,equal,mask,zero,bit,stop,sign,Velocity.friction]
  by_cases h : buttons.val = 0
  · by_cases rest : (velocity s.ram).speed.val = 0
    · have eq : s.ram 0x57 = 0 := by
        rw [← BitVec.toNat_inj]
        exact rest
      simp [h,rest,idle _ eq]
    · cases decide (128 ≤ (velocity s.ram).speed.val) <;> simp [h,rest]
  · cases decide (buttons.val % 2 = 1) <;> simp [h]

end Speedrun.Selector

#print axioms Speedrun.Selector.friction_model
