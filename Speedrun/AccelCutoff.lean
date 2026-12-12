import Speedrun.AccelWitness

namespace Speedrun.World11.Accel

/-- Positions close enough to reach the pipe by
tick 367. Extend the line beyond 367 to avoid truncated subtraction. -/
def viable (k : Nat) (x : Int) : Prop :=
  234496 ≤ x + 640 * (367 - (k : Int))

/-- A correction back to the leftmost pixel cannot matter from the
first call onwards, regardless of the fractional position. -/
theorem left_edge {k : Nat} {x : Int} (late : 1 ≤ k) (left : x < 256) :
    ¬ viable k x := by
  unfold viable
  omega

/-- Check the dynamics only for transitions ending inside the budget.
Even a transition from outside the budget must be checked if it comes
back inside. The net cap applies to these transitions throughout. -/
structure Candidate (n : Nat) where
  path : Nat → Frame
  input : Nat → Input
  start : path 0 = initial
  cap : ∀ k < n, viable (k+1) (path (k+1)).x → (path (k+1)).x - (path k).x ≤ 640
  step : ∀ k < n, viable (k+1) (path (k+1)).x → k < 32 →
    path (k+1) = (path k).next (input k)
  floor : ∀ k < n, viable (k+1) (path (k+1)).x → k < 22 →
    (path k).air = true → (input k).air = false → Flat input k

namespace Candidate
variable {n : Nat} (r : Candidate n)

theorem backward (finish : viable n (r.path n).x) (k : Nat) (le : k ≤ n) :
    viable k (r.path k).x := by
  by_cases last : k = n
  · subst k; exact finish
  · have ih := backward finish (k+1) (by omega)
    have := r.cap k (by omega) ih
    unfold viable at *
    omega
termination_by n-k

theorem lower (pipe : atBonusPipe (r.path n).x.toNat) : 368 ≤ n := by
  by_cases early : n ≤ 367
  · have lo := ((atBonusPipe_iff _).mp pipe).1
    have finish : viable n (r.path n).x := by unfold viable; omega
    let checked : Route n := {
      path := r.path
      input := r.input
      start := r.start
      step := fun k h => r.step k h (r.backward finish (k+1) h)
      floor := fun k h => r.floor k h (r.backward finish (k+1) h)
      tailCap := fun k h _ => r.cap k h (r.backward finish (k+1) h) }
    exact checked.lower pipe
  · omega

/-- Supply the opening certificate needed by the room clock. For a
slower route the abstract witness can wait at the target. -/
theorem arrival (pipe : atBonusPipe (r.path n).x.toNat) : Dash.Arrival n := by
  have time := r.lower pipe
  refine ⟨fun k => Dash.witness (min k 368),rfl,rfl,?_,?_⟩
  · intro k _
    by_cases h : k < 368
    · simpa only [Nat.min_eq_left (show k ≤ 368 by omega),
        Nat.min_eq_left (show k+1 ≤ 368 from h)] using
        Dash.witness_steps k h
    · simp only [Nat.min_eq_right (show 368 ≤ k by omega),Nat.min_eq_right (show 368 ≤ k+1 by omega)]
      exact ⟨by omega, fun short => by omega⟩
  · simp only [Nat.min_eq_right time]
    unfold atBonusPipe
    decide

end Candidate
end Speedrun.World11.Accel

#print axioms Speedrun.World11.Accel.Candidate.arrival
