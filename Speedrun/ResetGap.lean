import Speedrun.ResetLimits

namespace Speedrun.Warps.Skid
open Offsets

theorem BurstSteps.interval (steps : BurstSteps x v f l b) (start : v l ≤ 255)
    (time : b-l ≤ 15) (quiet : ¬ FastFour x v l b)
    (lo : l ≤ p) (le : p ≤ q) (hi : q ≤ b) :
    x q - x p ≤ 256*((q : Int)-p) := by
  induction le with
  | refl => omega
  | @step q h ih =>
    change p ≤ q at h
    have := ih (by omega)
    have := (steps.resetLimits start time quiet (by omega : l ≤ q) hi).1
    rw [Nat.succ_eq_add_one]
    omega

/-- A six-move drought costs at least 1,040 subpixels. The schedule
of any contender reaching pixel 477 allows at most 1,023. -/
theorem BurstSteps.resetSoon (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (far : 477*256 ≤ x b) (quiet : ¬ FastFour x v (a+1) b)
    (lo : a+1 ≤ d) (hi : j < b) (before : d ≤ j) (last : LargeReset x v j) :
    ∃ t, d ≤ t ∧ t ≤ j ∧ t < d+6 ∧ LargeReset x v t := by
  by_cases short : j < d+6
  · exact ⟨j,before,by omega,short,last⟩
  have time := (shortlist candidate opening).1
  have cheap : slip x a b < 1024 := by
    apply Int.lt_of_not_ge
    intro expensive
    have := ((schedule candidate opening).2.2 left right).2.2.2.2.2.2 expensive
    omega
  have gain := steps.suffixCount start time quiet lo (by omega : d+6 ≤ b)
  have pre := steps.interval start time quiet (by omega) lo (by omega)
  have post := steps.interval start time quiet (by omega : a+1 ≤ d+6) (by omega : d+6 ≤ b) (by omega)
  unfold slip at cheap
  obtain ⟨t,_,l,_,h,hit,_⟩ := resetCount.span (by omega : 1 ≤ resetCount x v d 6)
  exact ⟨t,l,by omega,by omega,hit⟩

/-- End the evidence window before the first exit beyond the checked
side columns. If the limit is reached, the preceding position is
already at least 478 and needs at least nine resets. -/
theorem BurstSteps.inside (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (right : x (a+1) < 469*256)
    (quiet : ¬ FastFour x v (a+1) b) :
    ∃ c, a+1 ≤ c ∧ c ≤ b ∧ (∀ t, a+1 ≤ t → t ≤ c → x t < 479*256) ∧
      (c = b ∨ (c < b ∧ 479*256 ≤ x (c+1) ∧ 478*256 ≤ x c ∧
        9 ≤ resetCount x v (a+1) (c-(a+1)))) := by
  have time := (shortlist candidate opening).1
  have order : a+1 ≤ b := by have := candidate.1.2.2.1; omega
  have cut (n : Nat) (h : a+1 ≤ n) :
      ∃ c, a+1 ≤ c ∧ c ≤ n ∧ (∀ t, a+1 ≤ t → t ≤ c → x t < 479*256) ∧
        (c = n ∨ (c < n ∧ 479*256 ≤ x (c+1))) := by
    induction h with
    | refl =>
      exact ⟨_,by omega,by omega,fun t l u ↦ by rw [show t=a+1 by omega]; omega,.inl rfl⟩
    | @step n h ih =>
      obtain ⟨c,l,u,bound,rfl|hit⟩ := ih
      · by_cases high : 479*256 ≤ x (c+1)
        · exact ⟨c,l,by omega,bound,.inr ⟨by omega,high⟩⟩
        refine ⟨c+1,by omega,by omega,?_,.inl rfl⟩
        intro t lo hi
        by_cases early : t ≤ c
        · exact bound t lo early
        rw [show t=c+1 by omega]
        omega
      exact ⟨c,l,by omega,bound,.inr ⟨by omega,hit.2⟩⟩
  obtain ⟨c,l,u,bound,eq|⟨lt,hit⟩⟩ := cut b order
  · exact ⟨c,l,u,bound,.inl eq⟩
  have cap := (steps.resetLimits start time quiet l lt).1
  obtain ⟨_,_,_,_,_,_,_,_,r,g,trace,_⟩ := candidate.1
  have cost := (pairedRecovery trace).2
  have post := candidate.2.1
  have pre := candidate.2.2.1 s opening
  have impact := candidate.1.1
  have remain := steps.interval start time quiet l u (by omega)
  have counts := steps.countBound start (by omega : a+1+(c-(a+1)) ≤ b) (by omega) quiet
  rw [show a+1+(c-(a+1))=c by omega] at counts
  have last := bound c l (by omega)
  unfold lost at cost pre post
  refine ⟨c,l,u,bound,.inr ⟨lt,hit,by omega,?_⟩⟩
  by_cases early : a ≤ 199 <;> omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.resetSoon
#print axioms Speedrun.Warps.Skid.BurstSteps.inside
