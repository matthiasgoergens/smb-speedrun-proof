import Speedrun.Selector

namespace Speedrun.Selector

/-- A successful postcondition can be weakened at the same exit. -/
theorem execute_mono (rom : ROM) (exit : Exit) (p q : CPU → Bool)
    (weaken : ∀ m, p m = true → q m = true)
    (fuel pc : Nat) (s : CPU) (x : Byte) (stack : List Byte) :
    execute rom exit p fuel pc s x stack = true → execute rom exit q fuel pc s x stack = true := by
  induction fuel generalizing pc s x stack with
  | zero => simp [execute]
  | succ fuel ih =>
    simp only [execute,choose]
    split
    · exact weaken _
    split
    all_goals
      first
      | exact ih _ _ _ _
      | exact id
      | (cases stack <;> first | exact id | exact ih _ _ _ _)
      | (split <;> first | exact weaken _ | exact id | exact ih _ _ _ _ |
            (split <;> first | exact id | exact ih _ _ _ _))

theorem run_mono (rom : ROM) (exit : Exit) (p q : RAM → Bool)
    (weaken : ∀ m, p m = true → q m = true)
    (fuel pc : Nat) (s : CPU) :
    run rom exit p fuel pc s = true → run rom exit q fuel pc s = true :=
  execute_mono rom exit (fun t => p t.ram) (fun t => q t.ram)
    (fun t => weaken t.ram) fuel pc s 0 []

end Speedrun.Selector
