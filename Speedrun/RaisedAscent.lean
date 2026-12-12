import Speedrun.OpeningJump

namespace Speedrun.Warps.Raised

/-- Five vertical updates starting at a contact in Y=96–112. Positions and
velocities are in 1/256 pixel units. Use the launch velocity *after*
jump initialisation, or zero when walking off. Permit zero acceleration
on a grounded update and any of the ordinary rising/falling forces. -/
structure Ascent where
  y : Nat → Int
  v : Nat → Int
  start : 96*256 ≤ y 0 ∧ y 0 < 113*256
  launch : v 0 = 0 ∨ ∃ c, v 0 = World11.Jump.launch c
  advance : ∀ i < 5, y (i+1) = y i + v i
  gravity : ∀ i < 5, (if v i < 0 then 30 else 0) ≤ v (i+1) - v i ∧
    v (i+1) - v i ≤ 144

/-- Even the fastest launch cannot clear the side probe on tick five.
Dropping the lower bound on gravity would allow Y=71. -/
theorem Ascent.height (a : Ascent) (i : Nat) (hi : i ≤ 5) :
    72 ≤ a.y i / 256 ∧ a.y i / 256 < 120 := by
  have initial : -1280 ≤ a.v 0 ∧ a.v 0 ≤ 0 := by
    rcases a.launch with h | ⟨c,h⟩
    · omega
    rw [h]
    cases c <;> decide
  have speed (k : Nat) (le : k ≤ 5) :
      -1280 + 30*(k : Int) ≤ a.v k ∧ a.v k ≤ 144*(k : Int) := by
    induction k with
    | zero => simpa using initial
    | succ k ih =>
      have := ih (by omega)
      have g := a.gravity k (by omega)
      split at g <;> omega
  have := a.start
  have step (k : Nat) (le : k < 5) :
      -1280 + 30*(k : Int) ≤ a.y (k+1) - a.y k ∧ a.y (k+1) - a.y k ≤ 144*(k : Int) := by
    have := a.advance k le
    have := speed k (by omega)
    omega
  have s0 := step 0 (by decide)
  have s1 := step 1 (by decide)
  have s2 := step 2 (by decide)
  have s3 := step 3 (by decide)
  have s4 := step 4 (by decide)
  simp only [Nat.reduceAdd] at s0 s1 s2 s3 s4
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

end Speedrun.Warps.Raised
#print axioms Speedrun.Warps.Raised.Ascent.height
