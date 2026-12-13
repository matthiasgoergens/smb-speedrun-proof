import Speedrun.ReleaseWindow
import Speedrun.LateRecovery

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

/-- Early releases need only the second recovery check. For later
releases the time left to reach the pipe already forces the position. -/
def ReleaseCheck (rom : Selector.ROM) (x : Nat → Int) (a b n : Nat) :=
  if b ≤ 212 then SecondCheck rom x b else PipeScroll.LateRecovery rom x a b n

/-- Common range independent of the room clock and pipe overshoot. -/
structure FirstWallRange (x : Nat → Int) (a b : Nat) : Prop where
  aligned : 467*256 ≤ x (a+1)
  right : x (a+1) < 469*256
  cap : DriftCapAt x a b
  duration : a+10 ≤ b ∧ b ≤ a+14
  cost : slip x a b ≤ 671
  release : 477*256+160 ≤ x b
  late : a+13 ≤ b → 478*256+96+640*((b:Int)-a-13) ≤ x b

theorem firstWallRange (code : DriftCode rom) (feet : ClearFeet rom)
    (room : Room x n count) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x a b) (motion : MotionPrefix x a b)
    (budget : PipeBudget x a b n) (short : n ≤ 576)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1)<469*256)
    (approach : x (a+1)<468*256 → Approach rom x a)
    (check : ReleaseCheck rom x a b n) : FirstWallRange x a b := by
  have start := room.start
  have pipe := room.pipe
  have travel := mono room.cap (Nat.zero_le n) (Nat.le_refl n)
  have first := candidate.2.2.1 s opening
  have early := ((schedule candidate opening).2.2 left right).2.2.2.1
  obtain ⟨hit,drift,time,_,_,_,rise,_,v,f,trace,_⟩ := candidate.1
  have gain := (pairedRecovery trace).1
  have two := charge (recovery_window trace (k := 2) (by decide) (by decide))
  rw [show deficit Recovery.limit 2 = 1184 by decide] at two
  unfold lost at first two
  have reach (small : x b/256 - x (a+1)/256 ≤ 10) (low : b ≤ 212) :
      477*256+160 ≤ x b := by
    have := SecondCheck.reach code candidate left small (by simpa [ReleaseCheck,low] using check)
    omega
  have price : lost x b ≤ 13856 := by
    unfold ReleaseCheck at check
    split at check
    · unfold lost
      by_cases small : x b/256 - x (a+1)/256 ≤ 10
      · have := reach small (by omega)
        omega
      omega
    exact check.price code.pair.movement room short candidate budget (by unfold lost at travel; omega)
  unfold lost at price
  have bound : slip x a b ≤ 975 := by
    unfold slip
    by_cases k : (b:Int)-a-1 ≤ 11 <;> omega
  have cap := releaseCap motion (by omega) bound (by unfold slip; omega) drift
  have narrow (l : x (a+1)<467*256+64) :=
    ((approach (by omega)).loss code.pair.movement code.pair.wall feet cap (by omega)).2.1 l
  have far : 477*256+160 ≤ x b := by
    by_cases small : x b/256 - x (a+1)/256 ≤ 10
    · by_cases low : b ≤ 212
      · exact reach small low
      omega
    by_cases before : x (a+1)<467*256
    · have := narrow (by omega)
      unfold slip at this
      omega
    omega
  have aligned : 467*256+64 ≤ x (a+1) := by
    apply Int.le_of_not_gt
    intro low
    have := narrow low
    unfold slip at this
    omega
  have later : 200 ≤ a := by omega
  refine ⟨by omega,right,cap,by omega,?_,far,by omega⟩
  unfold slip
  by_cases k : (b:Int)-a-1 ≤ 11 <;> omega

#print axioms firstWallRange
end Speedrun.Warps.WorldStore
