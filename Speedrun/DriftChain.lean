import Speedrun.BurstBudget
import Speedrun.BurstCall
import Speedrun.SkidDrift

namespace Speedrun.Warps.Skid
open Selector

/-- The impact and release leave no positive speed byte. Between
them link positions, packed velocities and facing, allowing a
different input and wall correction on every update. -/
def DriftChain (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ (v : Nat → Int) (f : Nat → Nat), v (a+1) ≤ (255 : Int) ∧ v b ≤ 255 ∧
    ∀ t, a+1 ≤ t → t < b →
      BurstCall rom (x t) (x (t+1)) (v t) (v (t+1)) (f t) (f (t+1))

theorem BurstSteps.onlyTwelve (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255) (stop : v b ≤ 255)
    (lo : a+1 ≤ m) (hi : m < b) (gain : x m+256 < x (m+1)) :
    b = a+13 ∧ x b < 477*256 ∧ 1120 ≤ slip x a b := by
  have time := (shortlist candidate opening).1
  obtain ⟨_,limit,sched⟩ := schedule candidate opening
  obtain ⟨_,_,_,_,_,_,cases⟩ := sched left right
  have cost := steps.burst start stop (by omega) lo hi gain
  unfold slip at *
  have := cases (by omega)
  omega

theorem DriftChain.cap (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (path : DriftChain rom x a b) :
    ∀ t, a+1 ≤ t → t < b → x (t+1)-x t ≤ 256 := by
  obtain ⟨v,f,start,stop,moves⟩ := path
  have steps : BurstSteps x v f (a+1) b :=
    fun t lo hi ↦ (moves t lo hi).bound movement wall
  intro t lo hi
  apply Int.le_of_not_gt
  intro fast
  have := steps.onlyTwelve candidate opening left right start stop lo hi (by omega)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.DriftChain.cap
