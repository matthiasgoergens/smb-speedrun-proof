import Speedrun.CoastGravity

namespace Speedrun.Warps.Skid
open Selector NES

abbrev GravityTest := Byte → Byte → Byte → Byte → Bool

/-- Player path after the spring check. Includes the velocity clamp
and the return through the saved zero accumulator. -/
def gravityCall (rom : ROM) (s : CPU) (test : GravityTest) :=
  execute rom (.rtsX 0) (fun t ↦ test (t.ram 0xce) (t.ram 0x416)
    (t.ram 0x9f) (t.ram 0x433)) 50 0xbf59 s 0 []

def gravityResult (m : RAM) (test : GravityTest) :=
  let frac := arithmetic (m 0x416) (m 0x433) true false
  let force := arithmetic (m 0x433) (m 0x709) true false
  let speed := (arithmetic (m 0x9f) 0 true force.2).1
  let done := fun v f ↦ choose (equal 0 0) (test (yAdder m) frac.1 v f) false
  let free := done speed force.1
  choose (speed - 4).msb free (choose (inv (ge force.1 128)) free (done 4 0))

def PlayerGravity (rom : ROM) :=
  ∀ s test, gravityCall rom s test =
    choose (inv (s.ram 0x9f).msb) (gravityResult s.ram test) (gravityResult s.ram test)

def packedY (m : RAM) : Int := 256*(m 0xce).toNat + ((m 0x416).toNat : Int)

def Integrate (rom : ROM) (y v z w : Int) (g : Nat) :=
  ∃ s : CPU, packedY s.ram = y ∧ verticalSpeed s.ram = v ∧ (s.ram 0x709).toNat = g ∧
    gravityCall rom s (fun p f u r ↦ decide (256*p.toNat + (f.toNat : Int) = z ∧
      256*signedByte u.toFin + (r.toNat : Int) = w)) = true

/-- Changing just the height byte does not change the velocity
returned by gravity. Use a safe height to reason about speed alone. -/
theorem Integrate.rebaseLow (code : PlayerGravity rom) (step : Integrate rom y v z w g) :
    ∃ p q, 1280 ≤ p ∧ p < 101*256 ∧ Integrate rom p v q w g := by
  obtain ⟨s,rfl,rfl,rfl,seen⟩ := step
  let t := s.store 0xce 100
  let f := (arithmetic (t.ram 0x416) (t.ram 0x433) true false).1
  refine ⟨packedY t.ram,256*(yAdder t.ram).toNat + (f.toNat : Int),?_,?_,
    t,rfl,rfl,rfl,?_⟩
  · change 1280 ≤ 256*(100 : Int) + (t.ram 0x416).toNat
    omega
  · change 256*(100 : Int) + (t.ram 0x416).toNat < 101*256
    omega
  rw [code] at seen ⊢
  simp only [choose,ite_self,gravityResult,inv,equal,beq_self_eq_true,↓reduceIte] at seen ⊢
  simp [t,f,CPU.store] at *
  split at seen
  · split <;> first | contradiction | exact seen.2
  split at seen <;> repeat' first | assumption | contradiction | exact seen.2 | split

theorem Integrate.rebase (code : PlayerGravity rom) (step : Integrate rom y v z w g) :
    ∃ p q, 1280 ≤ p ∧ p < 207*256 ∧ Integrate rom p v q w g := by
  obtain ⟨p,q,lo,hi,call⟩ := step.rebaseLow code
  exact ⟨p,q,lo,by omega,call⟩

private theorem high (u : Byte) (c : Bool)
    (lo : -5 ≤ signedByte u.toFin) (hi : signedByte u.toFin < 0) :
    let w := (arithmetic u 0 true c).1
    (w-4).msb = true ∧ signedByte w.toFin = signedByte u.toFin + (c.toNat : Int) := by
  revert u c
  decide +kernel

private theorem sumByte (a b : Byte) :
    let z := arithmetic a b true false
    (z.1.toNat : Int) + 256*z.2.toNat = (a.toNat : Int)+b.toNat := by
  simp only [arithmetic,↓reduceIte,BitVec.toNat_ofNat,Bool.toNat_false]
  have bit (t : Bool) : t.toNat = if t then 1 else 0 := by cases t <;> rfl
  simp only [bit,decide_eq_true_eq]
  split <;> omega

/-- No wrap or clamp on an ordinary rising step, including the
update which first makes velocity nonnegative. -/
theorem Integrate.rise (code : PlayerGravity rom) (step : Integrate rom y v z w g)
    (margin : 1280 ≤ y) (lo : -1280 ≤ v) (up : v < 0) :
    z = y+v ∧ w = v+g := by
  obtain ⟨s,rfl,rfl,rfl,seen⟩ := step
  unfold verticalSpeed at lo up
  obtain ⟨neg,speed⟩ := high (s.ram 0x9f)
    (arithmetic (s.ram 0x433) (s.ram 0x709) true false).2 (by omega) (by omega)
  rw [code] at seen
  simp only [choose,ite_self,gravityResult,neg,↓reduceIte,equal,beq_self_eq_true,
    decide_eq_true_eq] at seen
  obtain ⟨pos,vel⟩ := seen
  have force := sumByte (s.ram 0x433) (s.ram 0x709)
  have frac := sumByte (s.ram 0x416) (s.ram 0x433)
  have sign : (s.ram 0x9f).toNat = signedByte (s.ram 0x9f).toFin + 256 := by
    unfold signedByte at *
    simp only [BitVec.val_toFin] at *
    split at up <;> split <;> omega
  have pixel : (yAdder s.ram).toNat =
      ((s.ram 0x9f).toNat + (s.ram 0xce).toNat +
        (arithmetic (s.ram 0x416) (s.ram 0x433) true false).2.toNat) % 256 := by
    simp [yAdder,arithmetic]
  unfold packedY at margin ⊢
  unfold verticalSpeed
  omega

/-- The clamp tests both bytes of the velocity after adding gravity. -/
theorem Integrate.descendWithin (code : PlayerGravity rom) (step : Integrate rom y v z w g)
    (height : y+v < 65536) (down : 0 ≤ v) (safe : v < 8192 ∨ 0 ≤ w) :
    z = y+v ∧ w = (if 1024 ≤ v+g ∧ 128 ≤ (v+g)%256 then 1024 else v+g) := by
  obtain ⟨s,rfl,rfl,rfl,seen⟩ := step
  have highByte (u : Byte) (c : Bool)
      (lo : 0 ≤ signedByte u.toFin) :
      ((arithmetic u 0 true c).1 - 4).msb = false → 4 ≤ signedByte u.toFin + (c.toNat : Int) := by
    revert u c
    decide +kernel
  have free (u : Byte) (c : Bool)
      (lo : 0 ≤ signedByte u.toFin) :
      ((arithmetic u 0 true c).1 - 4).msb = true → signedByte u.toFin + (c.toNat : Int) < 4 := by
    revert u c
    decide +kernel
  have speedByte (u : Byte) (c : Bool)
      (lo : 0 ≤ signedByte u.toFin) :
      (u.toNat : Int) = signedByte u.toFin ∧
      (signedByte (arithmetic u 0 true c).1.toFin = signedByte u.toFin + (c.toNat : Int) ∨
        (signedByte u.toFin = 127 ∧ signedByte (arithmetic u 0 true c).1.toFin = -128)) := by
    revert u c
    decide +kernel
  unfold verticalSpeed at down safe height ⊢
  have small := free (s.ram 0x9f)
    (arithmetic (s.ram 0x433) (s.ram 0x709) true false).2 (by omega)
  have clamp := highByte (s.ram 0x9f)
    (arithmetic (s.ram 0x433) (s.ram 0x709) true false).2 (by omega)
  obtain ⟨sign,speed⟩ := speedByte (s.ram 0x9f)
    (arithmetic (s.ram 0x433) (s.ram 0x709) true false).2 (by omega)
  have force := sumByte (s.ram 0x433) (s.ram 0x709)
  have frac := sumByte (s.ram 0x416) (s.ram 0x433)
  have pixel : (yAdder s.ram).toNat =
      ((s.ram 0x9f).toNat + (s.ram 0xce).toNat +
        (arithmetic (s.ram 0x416) (s.ram 0x433) true false).2.toNat) % 256 := by
    simp [yAdder,arithmetic]
  rw [code] at seen
  simp only [choose,ite_self,gravityResult,equal,beq_self_eq_true,↓reduceIte,
    show signedByte (4 : Byte).toFin = 4 by decide,
    show (0 : Byte).toNat = 0 by decide] at seen
  unfold packedY at height ⊢
  split at seen
  · rename_i low
    specialize small low
    simp only [decide_eq_true_eq] at seen
    split <;> omega
  rename_i large
  specialize clamp (by simpa using large)
  have bound (u : Byte) : inv (ge u 128) = true ↔ u.toNat < 128 := by
    revert u
    decide +kernel
  simp only [bound] at seen
  split at seen <;> simp only [decide_eq_true_eq] at seen <;> split <;> omega

/-- The clamp tests both bytes of the velocity after adding gravity. -/
theorem Integrate.descendExact (code : PlayerGravity rom) (step : Integrate rom y v z w g)
    (height : y < 207*256) (down : 0 ≤ v) (speed : v < 8192) :
    z = y+v ∧ w = (if 1024 ≤ v+g ∧ 128 ≤ (v+g)%256 then 1024 else v+g) := by
  exact step.descendWithin code (by omega) down (.inl speed)

/-- On a non-wrapping descent the only alternative to adding the
selected gravity is resetting the packed speed to exactly 1024. -/
theorem Integrate.descendAtFoot (code : PlayerGravity rom) (step : Integrate rom y v z w g)
    (height : y < 207*256) (down : 0 ≤ v) (speed : v < 8192) :
    z = y+v ∧ ((w = v+g ∧ (w < 1024 ∨ w%256 < 128)) ∨ w = 1024 ∧ 1024 ≤ v+g) := by
  obtain ⟨pos,vel⟩ := step.descendExact code height down speed
  split at vel <;> omega

/-- On a non-wrapping descent the only alternative to adding the
selected gravity is resetting the packed speed to exactly 1024. -/
theorem Integrate.descend (code : PlayerGravity rom) (step : Integrate rom y v z w g)
    (height : y < 184*256) (down : 0 ≤ v) (speed : v < 1536) :
    z = y+v ∧ ((w = v+g ∧ (w < 1024 ∨ w%256 < 128)) ∨ w = 1024 ∧ 1024 ≤ v+g) := by
  exact step.descendAtFoot code (by omega) down (by omega)

/-- A descending call may clamp the new speed, but cannot drop
below four pixels per update when it does. The phase bound
includes the two fast-jump overshoots above five pixels. -/
theorem Integrate.fall (code : PlayerGravity rom) (step : Integrate rom y v z w g)
    (height : y < 184*256) (down : 0 ≤ v) (phase : v+y%256 < 1536) (rate : 96 ≤ g) :
    z = y+v ∧ min 1024 (v+96) ≤ w ∧ z/256 ≤ y/256+5 := by
  obtain ⟨pos,vel⟩ := step.descend code height down (by omega)
  omega

/-- The velocity update is independent of the height carry. -/
theorem Integrate.afterWrap (code : PlayerGravity rom) (step : Integrate rom y v z w g)
    (down : 0 ≤ v) (after : 0 ≤ w) :
    w = (if 1024 ≤ v+g ∧ 128 ≤ (v+g)%256 then 1024 else v+g) := by
  obtain ⟨p,q,_,hi,rebased⟩ := step.rebaseLow code
  have upper : v < 32768 := by
    obtain ⟨s,_,rfl,_⟩ := step
    have bound (u : Byte) : signedByte u.toFin < 128 := by revert u; decide +kernel
    have := bound (s.ram 0x9f)
    unfold verticalSpeed
    omega
  exact (rebased.descendWithin code (by omega) down (.inr after)).2

#print axioms Integrate.afterWrap
#print axioms Integrate.descendWithin
#print axioms Integrate.descendExact
#print axioms Integrate.descendAtFoot
#print axioms Integrate.descend
#print axioms Integrate.fall
end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.Integrate.rise
