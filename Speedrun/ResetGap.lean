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

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.resetSoon
