import Std

namespace Speedrun

/-- A single unit of the chosen clock. The state can include the clock phase. -/
inductive Runs (step : State → State → Prop) : Nat → State → State → Prop
  | zero (s) : Runs step 0 s s
  | tick : Runs step n s t → step t u → Runs step (n + 1) s u

/-- Every concrete step must be represented, including steps that make no game progress. -/
theorem Runs.project {step : State → State → Prop} {abstract : Abstract → Abstract → Prop}
    (project : State → Abstract)
    (sound : ∀ ⦃s t⦄, step s t → abstract (project s) (project t))
    (run : Runs step n s t) : Runs abstract n (project s) (project t) := by
  induction run with
  | zero s => exact .zero _
  | tick _ edge ih => exact .tick ih (sound edge)

/-- A lower bound on remaining time can decrease by at most one per tick. -/
theorem Runs.potential {step : State → State → Prop} (remaining : State → Nat)
    (decrease : ∀ ⦃s t⦄, step s t → remaining s ≤ remaining t + 1)
    (run : Runs step n s t) : remaining s ≤ remaining t + n := by
  induction run with
  | zero s => simp
  | tick _ edge ih =>
    have h := decrease edge
    omega

/-- A replay meeting a certified lower bound minimises ticks from its start state. -/
theorem replay_optimal {step : State → State → Prop} {abstract : Abstract → Abstract → Prop}
    (goal : State → Prop) (project : State → Abstract) (remaining : Abstract → Nat)
    (sound : ∀ ⦃s t⦄, step s t → abstract (project s) (project t))
    (decrease : ∀ ⦃s t⦄, abstract s t → remaining s ≤ remaining t + 1)
    (finish : ∀ ⦃s⦄, goal s → remaining (project s) = 0)
    (lower : time ≤ remaining (project start))
    (replay : Runs step time start endpoint) (replayGoal : goal endpoint) :
    (∃ s, Runs step time start s ∧ goal s) ∧
      ∀ n s, Runs step n start s → goal s → time ≤ n := by
  refine ⟨⟨endpoint, replay, replayGoal⟩, ?_⟩
  intro n s run complete
  have bound := (run.project project sound).potential remaining decrease
  rw [finish complete, Nat.zero_add] at bound
  exact Nat.le_trans lower bound

end Speedrun

#print axioms Speedrun.replay_optimal
