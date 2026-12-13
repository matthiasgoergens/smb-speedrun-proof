import Speedrun.RecoveryTail
import Speedrun.PipeBrake

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- The stronger braking bound may also be supplied by direct
displacement evidence when calls on the pipe tick are unavailable. -/
def BrakeEvidence (rom : ROM) (x : Nat → Int) (n : Nat) :=
  lost x (n-6) + 1952 ≤ lost x n ∨ BrakeCalls rom x (n-6)

theorem budget24 {b : Nat} (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+24 ≤ n-6) :
    lost x (b+24) ≤ 21616 ∧ (BrakeEvidence rom x n → lost x (b+24) ≤ 21600) := by
  have post := mono room.cap endpt (by omega)
  have pipe := room.pipe
  have stopCost := charge room.brake
  rw [show deficit stop 6 = 1936 by decide,show n-6+6=n by omega] at stopCost
  have endLoss : lost x n ≤ 23552 := by unfold lost; omega
  refine ⟨by omega,?_⟩
  intro evidence
  have stronger : lost x (n-6) + 1952 ≤ lost x n := by
    rcases evidence with h | h
    · exact h
    have := pipeBrake code room.brake h
    rwa [show n-6+6=n by omega] at this
  omega

theorem tailDeadline (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (early : b ≤ 216)
    (r : Recovery.Trace x b 24 v f) (calls : TailCalls rom x b v f air) :
    lost x b ≤ 14096 ∧ (BrakeEvidence rom x n → lost x b ≤ 14080) := by
  have start := room.start
  have pipe := room.pipe
  have travel := mono room.cap (Nat.zero_le n) (Nat.le_refl n)
  have endpt : b+24 ≤ n-6 := by unfold lost at travel; omega
  have post := mono room.cap endpt (by omega)
  have budget := budget24 code room short endpt
  have recovery := (tailPrice code r calls).1
  exact ⟨by omega,fun brake ↦ by have := budget.2 brake; omega⟩

/-- All three four-pixel-shortfall schedules at the first wall miss
the deadline. No running-flag continuity or vertical data needed. -/
theorem excludeFour (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (r : Recovery.Trace x b 24 v f) (calls : TailCalls rom x b v f air)
    (brake : BrakeEvidence rom x n) : slip x a b < 1024 := by
  obtain ⟨_,_,_,early,_,_,cases⟩ := (schedule candidate opening).2.2 left right
  have deadline := (tailDeadline code room short early r calls).2 brake
  unfold lost at deadline
  by_cases drift : 1024 ≤ slip x a b
  · have := cases drift
    omega
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.tailDeadline
#print axioms Speedrun.Warps.Skid.excludeFour
