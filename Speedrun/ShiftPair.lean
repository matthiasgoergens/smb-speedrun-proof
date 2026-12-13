import Speedrun.DeepGate

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

/-- With less than two slow moves available we may choose between
two disjoint pairs. Shift both one move later when the drift lasts
at least ten moves, so the foot probes start farther right. -/
theorem shiftPair (code : DriftCode rom) (feet : ClearFeet rom)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (motion : MotionPrefix x a b) (right : x (a+1) < 469*256)
    (approach : x (a+1)<468*256 → Approach rom x a)
    (len : a+10 ≤ b) (loss : slip x a b ≤ 383) :
    ∃ i, DeepPair x a b i := by
  have time := (Skid.shortlist candidate opening).1
  obtain ⟨v,f,slow,steps⟩ := motion
  rw [show min b (a+17) = b by omega] at steps
  unfold slip at loss
  have quiet : ¬ FastFour x v (a+1) b := by
    intro fast
    have := steps.fastCost slow (by omega) fast
    omega
  have seg (p q : Nat) (lo : a+1 ≤ p) (mid : p ≤ q) (hi : q ≤ b) :=
    steps.interval slow (by omega) quiet lo mid hi
  have cap : DriftCapAt x a b := fun t lo hi ↦ by
    have := seg t (t+1) lo (by omega) hi
    omega
  have near : 468*256 ≤ x (a+1)+32 := by
    apply Int.le_of_not_gt
    intro small
    have := (approach (by omega)).two code.pair.movement code.pair.wall feet cap (by omega) small
    have := seg (a+3) b (by omega) (by omega) (by omega)
    omega
  let z := if a+10 = b then a+1 else a+2
  have front : a+1 ≤ z ∧ z ≤ a+2 ∧ z+9 ≤ b := by unfold z; split <;> omega
  obtain ⟨i,lo,hi,first,last⟩ := twoPairs front (by unfold slip; omega) seg
  have := seg (a+1) (i+1) (by omega) (by omega) (by omega)
  have := seg (i+1) b (by omega) (by omega) (by omega)
  have := seg (a+1) (i+7+1) (by omega) (by omega) (by omega)
  refine ⟨i,by omega,by omega,by omega,first,last,
    ⟨by omega,by omega,by omega,.inl (by omega),by omega,by omega,by omega,?_⟩,
    by omega,by omega,by unfold slip; omega,by omega,.inl ⟨by omega,.inl last⟩⟩
  intro t lt le
  have := seg (a+1) (t+1) (by omega) (by omega) (by omega)
  have := seg (t+1) b (by omega) (by omega) (by omega)
  by_cases later : a+2 ≤ i
  · omega
  have start : 468*256 ≤ x (a+1) := by
    apply Int.le_of_not_gt
    intro low
    have := (approach low).first code.pair.movement code.pair.wall feet low
      (cap _ (by omega) (by omega))
    rw [show i = a+1 by omega] at first
    omega
  have short : a+10 = b := by unfold z at lo; split at lo <;> omega
  obtain ⟨_,_,_,_,_,_,rise,_,v',f',trace,_⟩ := candidate.1
  have := (pairedRecovery trace).1
  omega

#print axioms shiftPair
end Speedrun.Warps.WorldStore
