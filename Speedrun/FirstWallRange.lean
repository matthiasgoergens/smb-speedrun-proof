import Speedrun.ReleaseWindow
import Speedrun.LateRecovery

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

/-- Early releases need only the second recovery check. For later
releases the time left to reach the pipe already forces the position. -/
def ReleaseCheck (rom : Selector.ROM) (x : Nat → Int) (a b n : Nat) :=
  if b ≤ 212 then SecondCheck rom x b
  else if b = 213 then PipeScroll.LateRecovery rom x a b n
  else b = 214 → a ≤ 200 → n = 576 → x n < 1348*256+240 → PipeScroll.Entry x a b n

theorem releaseOfFullTail (tail : Skid.PipeScroll.FullTail rom x a b n)
    (second : SecondCheck rom x b) : ReleaseCheck rom x a b n := by
  unfold ReleaseCheck
  split
  · exact second
  split
  · exact tail.lateRecovery
  exact fun _ _ _ _ ↦ tail.1

/-- Common range independent of the room clock and pipe overshoot. -/
structure FirstWallRange (x : Nat → Int) (a b : Nat) : Prop where
  aligned : 467*256 ≤ x (a+1)
  right : x (a+1) < 469*256
  cap : DriftCapAt x a b
  duration : a+10 ≤ b ∧ b ≤ a+16
  cost : slip x a b ≤ 671
  release : 477*256+160 ≤ x b
  late : a+13 ≤ b → 478*256+96+256*((b:Int)-a-13) ≤ x b

theorem firstWallRange (code : DriftCode rom) (feet : ClearFeet rom)
    (room : Room x n count) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x a b) (motion : MotionPrefix x a b)
    (budget : PipeBudget x a b n) (short : n ≤ 576)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1)<469*256)
    (approach : x (a+1)<468*256 → Approach rom x a)
    (check : ReleaseCheck rom x a b n) : FirstWallRange x a b := by
  have size := room.room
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
  have endLoss := (pairedRecovery trace).2
  have post := candidate.2.1
  unfold lost at endLoss post
  have late (t : 213 ≤ b) :
      478*256+96+256*min ((b:Int)-213) (max 0 ((b:Int)-a-13)) ≤ x b := by
    unfold ReleaseCheck at check
    split at check
    · omega
    split at check
    · have := check.price code.pair.movement room short candidate budget (by unfold lost at travel; omega)
      unfold lost at this
      omega
    by_cases edge : b = 214 ∧ a ≤ 200
    · have rest := mono room.cap (by unfold lost at travel; omega : b+21 ≤ n-6) (by omega)
      by_cases close : n = 576 ∧ x n < 1348*256+240
      · have still := (check edge.1 edge.2 close.1 close.2).still room short candidate budget
        have five : Window x (n-6) 5 stop := fun i h ↦ room.brake i (by omega)
        have brake := charge five
        rw [show deficit stop 5 = 1536 by decide,show n-6+5=n-1 by omega] at brake
        unfold lost at brake rest
        omega
      have brake := charge room.brake
      rw [show deficit stop 6 = 1936 by decide,show n-6+6=n by omega] at brake
      unfold lost at brake rest
      omega
    omega
  have pos : 477*256 ≤ x b := by
    by_cases low : b ≤ 212
    · by_cases small : x b/256 - x (a+1)/256 ≤ 10
      · have := reach small low
        omega
      omega
    have := late (by omega)
    omega
  have bound : slip x a b ≤ 815 := by
    unfold slip
    by_cases low : b ≤ 212
    · omega
    have := late (by omega)
    omega
  have clock := (schedule candidate opening).2.1
  have cap := releaseCapOfBudget motion (by omega) (.inr ⟨bound,by unfold slip; omega⟩) drift
  have narrow (l : x (a+1)<467*256+64) :=
    ((approach (by omega)).loss code.pair.movement code.pair.wall feet cap (by omega)).2.1 l
  have far : 477*256+160 ≤ x b := by
    by_cases small : x b/256 - x (a+1)/256 ≤ 10
    · by_cases low : b ≤ 212
      · exact reach small low
      have := late (by omega)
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
    by_cases e : b ≤ 212
    · omega
    have := late (by omega)
    omega
  have later : 200 ≤ a := by omega
  have long (h : a+13 ≤ b) : 478*256+96+256*((b:Int)-a-13) ≤ x b := by
    have := late (by omega)
    omega
  refine ⟨by omega,right,cap,by omega,?_,far,long⟩
  unfold slip
  by_cases h : a+13 ≤ b
  · have := long h
    omega
  omega

#print axioms firstWallRange
end Speedrun.Warps.WorldStore
