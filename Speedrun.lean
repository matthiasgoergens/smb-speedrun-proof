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

namespace Speedrun

/-- Each layer covers the states at its tick. It may include extra states. -/
def checkLayers [BEq State] (successors : State → List State) (goal : State → Bool)
    (layer : List State) (rest : List (List State)) : Bool :=
  layer.all (fun s ↦ !goal s) &&
    match rest with
    | [] => true
    | next :: later =>
      layer.all (fun s ↦ (successors s).all next.contains) &&
        checkLayers successors goal next later

theorem checkLayers_sound [BEq State] [LawfulBEq State]
    {step : State → State → Prop} (successors : State → List State) (goal : State → Bool)
    (covers : ∀ ⦃s t⦄, step s t → t ∈ successors s)
    {layer : List State} {rest : List (List State)}
    (checked : checkLayers successors goal layer rest = true)
    (startIn : start ∈ layer) (run : Runs step n start endpoint)
    (deadline : n ≤ rest.length) : goal endpoint = false := by
  -- Split off the first edge, since each certificate layer covers the next tick.
  have split {s t} {k : Nat} (r : Runs step (k + 1) s t) :
      ∃ u, step s u ∧ Runs step k u t := by
    generalize heq : k + 1 = m at r
    induction r generalizing k with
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
  induction rest generalizing layer start n with
  | nil =>
    have : n = 0 := by simpa using deadline
    subst n
    cases run
    simp only [checkLayers, Bool.and_true, List.all_eq_true, Bool.not_eq_true'] at checked
    exact checked _ startIn
  | cons next later ih =>
    simp only [checkLayers, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.contains_iff_mem] at checked
    cases n with
    | zero =>
      cases run
      exact checked.1 _ startIn
    | succ k =>
      obtain ⟨u, first, tail⟩ := split run
      exact ih checked.2.2 (checked.2.1 _ startIn _ (covers first)) tail (by simpa using deadline)

end Speedrun

-- A two-tick chain. The earlier deadline succeeds and the actual finish is detected.
example : Speedrun.checkLayers (fun (s : Nat) => [s + 1]) (· == 2) [0] [[1]] = true := by
  decide

example : Speedrun.checkLayers (fun (s : Nat) => [s + 1]) (· == 2) [0] [[1], [2]] = false := by
  decide

example : Speedrun.checkLayers (fun (s : Nat) => [s + 1]) (· == 2) [0] [[]] = false := by
  decide

#print axioms Speedrun.checkLayers_sound
