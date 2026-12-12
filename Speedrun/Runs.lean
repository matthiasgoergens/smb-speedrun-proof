import Std

namespace Speedrun

/-- A single unit of the chosen clock. The state can include the clock phase. -/
inductive Runs (step : State → State → Prop) : Nat → State → State → Prop
  | zero (s) : Runs step 0 s s
  | tick : Runs step n s t → step t u → Runs step (n + 1) s u

/-- A lower bound on remaining time can decrease by at most one per tick. -/
theorem Runs.potential {step : State → State → Prop} (remaining : State → Nat)
    (decrease : ∀ ⦃s t⦄, step s t → remaining s ≤ remaining t + 1)
    (run : Runs step n s t) : remaining s ≤ remaining t + n := by
  induction run with
  | zero s => simp
  | tick _ edge ih =>
    have h := decrease edge
    omega

/-- Invert a nonempty run at its first edge. -/
theorem Runs.uncons {step : State → State → Prop} (run : Runs step (k + 1) s t) :
    ∃ u, step s u ∧ Runs step k u t := by
  generalize heq : k + 1 = m at run
  induction run generalizing k with
  | zero => omega
  | @tick j s v t previous edge ih =>
    cases j with
    | zero =>
      cases previous
      have : k = 0 := by omega
      subst k
      exact ⟨t, edge, .zero _⟩
    | succ j =>
      have ⟨u, first, tail⟩ := ih (k := j) rfl
      have : k = j + 1 := by omega
      subst k
      exact ⟨u, first, .tick tail edge⟩

end Speedrun
