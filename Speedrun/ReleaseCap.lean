import Speedrun.DeepPrice

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

/-- The room clock rules out a move gaining more than one pixel,
including when the recorded velocity at release is unconstrained.
Before the last reset use the cost of the reset. After it charge
the uninterrupted acceleration through the end of the drift. -/
theorem releaseCapOfBudget (motion : MotionPrefix x a b) (time : a+1 ≤ b)
    (budget : (slip x a b ≤ 975 ∧ 384*((b:Int)-a-1)+slip x a b ≤ 5424) ∨
      (slip x a b ≤ 815 ∧ 384*((b:Int)-a-1)+slip x a b ≤ 6048))
    (avg : x b-x (a+1) ≤ 256*((b:Int)-a-1)) : DriftCapAt x a b := by
  unfold slip at budget
  have short : b-(a+1) ≤ 15 := by omega
  obtain ⟨v,f,slow,steps⟩ := motion
  rw [show min b (a+17) = b by omega] at steps
  obtain ⟨i,lo,hi,low,fast⟩ := lastBelow (z := 256) time (by omega : v (a+1) < 256)
  have pre := steps.average slow (by omega : a+1+(i-(a+1)) ≤ b) (by omega)
  rw [show a+1+(i-(a+1)) = i by omega] at pre
  have tail : BurstSteps x v f i b := fun j l h ↦ steps j (by omega) h
  have post := tail.average (by omega) (by omega : i+(b-i) ≤ b) (by omega)
  rw [show i+(b-i) = b by omega] at post
  intro t left right
  by_cases early : t < i
  · have init : BurstSteps x v f (a+1) i := fun j l h ↦ steps j l (by omega)
    apply Int.le_of_not_gt
    intro over
    have := init.burst slow (by omega) (by omega) left early (by omega)
    omega
  have len : b-i ≤ 9 := by
    apply Nat.le_of_not_gt
    intro long
    have run := steps.sustained lo (by omega) (by omega : i+(b-i) ≤ b)
      (by omega) (by omega) (fun j l h ↦ fast j l (by omega))
    rw [show i+(b-i)=b by omega] at run
    have table : ∀ k : Fin 16, 10 ≤ k.val →
        (976 ≤ 256*(k.val:Int) - (BurstSteps.distance k.val - 16) ∨
        5424 < 640*(k.val:Int) - (BurstSteps.distance k.val - 16)) ∧
        (816 ≤ 256*(k.val:Int) - (BurstSteps.distance k.val - 16) ∨
        6048 < 640*(k.val:Int) - (BurstSteps.distance k.val - 16)) := by decide
    have := table ⟨b-i,by omega⟩ long
    dsimp only at this
    omega
  have := steps.early lo (by omega) (by omega : i+(t-i) < b) (by omega)
  rw [show i+(t-i)=t by omega] at this
  exact this

theorem releaseCap (motion : MotionPrefix x a b) (time : a+1 ≤ b)
    (cost : slip x a b ≤ 975) (clock : 384*((b:Int)-a-1)+slip x a b ≤ 5424)
    (avg : x b-x (a+1) ≤ 256*((b:Int)-a-1)) : DriftCapAt x a b :=
  releaseCapOfBudget motion time (.inl ⟨cost,clock⟩) avg

#print axioms releaseCapOfBudget
#print axioms releaseCap
end Speedrun.Warps.WorldStore
