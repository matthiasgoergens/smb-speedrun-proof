import Speedrun.SelectorChain

namespace Speedrun.Selector

/-- Two successful tests on one execution hold at the same exit.
In particular the test used to prove a code contract can be joined
to a continuation which consumes the actual output. -/
theorem execute_shared (rom : ROM) (exit : Exit) (p q : CPU → Bool)
    (fuel pc : Nat) (s : CPU) (x : Byte) (stack : List Byte) :
    execute rom exit p fuel pc s x stack = true →
    execute rom exit q fuel pc s x stack = true →
    ∃ out, p out = true ∧ q out = true := by
  induction fuel generalizing pc s x stack with
  | zero => simp [execute]
  | succ fuel ih =>
    simp only [execute,choose]
    split
    · exact fun a b ↦ ⟨s,a,b⟩
    split
    all_goals
      first
      | exact ih _ _ _ _
      | exact fun h ↦ by contradiction
      | (cases stack <;> first | exact fun h ↦ by contradiction | exact ih _ _ _ _)
      | (repeat' first | exact fun a b ↦ ⟨_,a,b⟩ | exact fun h ↦ by contradiction |
          exact ih _ _ _ _ | split)

theorem run_shared {p q : RAM → Bool}
    (a : run rom exit p fuel pc s = true) (b : run rom exit q fuel pc s = true) :
    ∃ out, p out = true ∧ q out = true := by
  obtain ⟨t,h⟩ := execute_shared rom exit (fun t ↦ p t.ram) (fun t ↦ q t.ram) _ _ _ _ _ a b
  exact ⟨t.ram,h⟩

theorem toSelector_shared {p q : RAM → Bool}
    (a : toSelector rom s t u p = true) (b : toSelector rom s t u q = true) :
    ∃ out, p out = true ∧ q out = true := by
  unfold toSelector at a b
  obtain ⟨_,a,b⟩ := run_shared a b
  obtain ⟨_,a,b⟩ := run_shared a b
  exact run_shared a b

#print axioms toSelector_shared
end Speedrun.Selector
