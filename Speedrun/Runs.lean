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

end Speedrun
