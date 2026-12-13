import Speedrun.Offsets

namespace Speedrun.Warps.Skid
open Offsets

/-- The first move starts from a rightward push. Until move nine
a non-right facing update below the skid threshold can coast or
restart, but cannot add a full acceleration to the old speed. -/
structure Run (x : Nat → Int) (b : Nat) (v : Nat → Int) (f : Nat → Nat) : Prop
    extends Recovery.Trace x b 27 v f where
  first : v 1 ≤ 456
  skid : ∀ i < 9, 256 ≤ v i → v i < 2816 → f (i+1) ≠ 1 → v (i+1) ≤ 456 ∨ (f i ≠ 1 ∧ v (i+1) ≤ v i)

/-- A gain up to 456 on each of the first two moves, then 711+456
on move three. Subsequent moves can carry at most 228 extra units
while the faster paths are forced to face right. -/
def low (i : Nat) : Int :=
  if i = 0 then 255 else if i = 1 then 456 else if i = 2 then 912 else 483 + 228*i

/-- A prefix of n ground restrictions also bounds speed one move
later, since a fast path must already be facing right. -/
theorem prefixSpeed (r : Recovery.Trace x b 27 v f) (first : v 1 ≤ 456)
    (skids : ∀ j < n, 256 ≤ v j → v j < 2816 → f (j+1) ≠ 1 →
      v (j+1) ≤ 456 ∨ (f j ≠ 1 ∧ v (j+1) ≤ v j))
    (len : n ≤ 9) (hi : i ≤ n+1) :
    v i ≤ low i ∧ (i ≤ n → f i ≠ 1 → v i ≤ 711) := by
  induction i with
  | zero =>
    have := r.start
    simp [low]
    omega
  | succ i ih =>
    obtain ⟨upper,away⟩ := ih (by omega)
    have s := r.step i (by omega)
    have gain := s.gain
    have right := s.right
    have skid : i < n → 256 ≤ v i → v i < 2816 → f (i+1) ≠ 1 →
        v (i+1) ≤ 456 ∨ (f i ≠ 1 ∧ v (i+1) ≤ v i) := skids i
    simp only [low] at upper ⊢
    by_cases zero : i = 0
    · subst i
      simp
      omega
    repeat' split at upper
    all_goals repeat' split
    all_goals omega

theorem Run.ground (r : Run x b v f) (hi : i ≤ 10) :
    v i ≤ low i ∧ (i ≤ 9 → f i ≠ 1 → v i ≤ 711) :=
  prefixSpeed r.toTrace r.first r.skid (by decide) hi

/-- From tick ten allow immediate airborne turns with the full
running flag. Stop charging turn costs after tick nineteen. -/
def speed (i : Nat) : Int :=
  if i ≤ 10 then low i
  else 2803 + 416*min 9 ((i : Int)-10) + 456*max 0 ((i : Int)-19)

theorem Run.high (r : Run x b v f) (hi : i ≤ 27) :
    v i ≤ speed i ∧ (10 < i → i ≤ 19 → f i ≠ 1 → v i ≤ speed i - 40) := by
  induction i with
  | zero =>
    have := r.start
    simp [speed,low]
    omega
  | succ i ih =>
    by_cases small : i+1 ≤ 10
    · simp only [speed,small,↓reduceIte]
      have := (r.ground small).1
      omega
    obtain ⟨upper,away⟩ := ih (by omega)
    have s := r.step i (by omega)
    have gain := s.gain
    have right := s.right
    have turn := s.turn
    simp only [speed] at upper away ⊢
    by_cases edge : i = 10
    · subst i
      simp only [low] at upper ⊢
      omega
    simp only [show ¬ i ≤ 10 by omega,show ¬ i+1 ≤ 10 by omega,↓reduceIte] at upper away ⊢
    omega

def envelope (i : Nat) := speed (i+1)

theorem Run.window (r : Run x b v f) (hi : k ≤ 27) : Window x b k envelope := by
  intro i time
  have := (r.high (i := i+1) (by omega)).1
  have := r.move i (by omega)
  have bounds : ∀ j : Fin 27, 0 ≤ envelope j.val ∧ envelope j.val < 10496 := by decide +kernel
  have bound : 0 ≤ speed (i+1) ∧ speed (i+1) < 10496 := bounds ⟨i,by omega⟩
  unfold envelope
  omega

/-- The lead requirement forces twelve or more drift ticks. Even
granting full speed outside this one episode, that accounts for
16 more subpixels than the whole middle budget on the earlier bus. -/
theorem Run.price (r : Run x b v f)
    (hit : x (a+1) - x a ≤ 384)
    (pushes : x b - x (a+1) ≤ 256*((b : Int)-a-1))
    (lead : 21 ≤ x (b+15)/256 - x (a+1)/256) :
    a+13 ≤ b ∧ lost x a + 14240 ≤ lost x (b+27) := by
  have h := charge (r.window (k := 15) (by decide))
  have g := charge (r.window (k := 27) (by decide))
  rw [show deficit envelope 15 = 7376 by decide +kernel] at h
  rw [show deficit envelope 27 = 9376 by decide +kernel] at g
  unfold lost at *
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.Run.price
