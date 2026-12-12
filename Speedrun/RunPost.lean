import Speedrun.Selector

namespace Speedrun.Selector

/-- A successful postcondition can be weakened at the same exit. -/
theorem run_mono (rom : ROM) (exit : Exit) (p q : RAM → Bool)
    (weaken : ∀ m, p m = true → q m = true)
    (fuel pc : Nat) (s : CPU) :
    run rom exit p fuel pc s = true → run rom exit q fuel pc s = true := by
  induction fuel generalizing pc s with
  | zero => simp [run]
  | succ fuel ih =>
    simp only [run,choose]
    split
    · exact weaken _
    split
    all_goals
      first
      | exact ih _ _
      | exact id
      | (split <;> first | exact weaken _ | exact id | exact ih _ _ |
            (split <;> exact ih _ _))

end Speedrun.Selector
