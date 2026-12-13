import Speedrun.PipeReset
import Speedrun.QuietRetreat

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- No extra recovery moves or detailed selector calls. -/
theorem reset21 (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (trace : Recovery.Trace x b 21 v f) (slow : v 2 ≤ 255) :
    a+12 ≤ b ∧ b ≤ a+13 ∧ lost x b ≤ 13392 ∧
    lost x b + 8224 ≤ lost x (b+21) ∧ x (b+15) - x b ≤ 2544 ∧
    x (b+15) - x (b+2) ≤ 2512 ∧ x (b+2) ≤ x (b+1) := by
  have shifted : Recovery.Trace x (b+2) 19 (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) := by
    refine ⟨slow,fun i hi ↦ trace.step (2+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 2 i]
    exact trace.move (2+i) (by omega)
  obtain ⟨gain,loss⟩ := pairedNineteen shifted
  rw [show b+2+13 = b+15 by omega] at gain
  rw [show b+2+19 = b+21 by omega] at loss
  have init := trace.start
  have accel : v 1 ≤ max (v 0) 0 + 456 := (trace.step 0 (by decide)).gain
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := trace.move 0 (by decide)
  have second : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := trace.move 1 (by decide)
  have pre := candidate.2.2.1 s opening
  have budget := candidate.2.1
  obtain ⟨impact,cap,_,_,_,_,camera,_⟩ := candidate.1
  unfold lost at pre budget loss ⊢
  omega

/-- Necessary even without knowing the impact column, vertical
history, or any accelerations beyond the usual 21 moves. -/
structure SecondClock (x : Nat → Int) (a b n : Nat) : Prop where
  finish : 575 ≤ n ∧ n ≤ 576
  price : lost x b + 640*(576-(n:Int)) + (x n-1348*256) ≤ 13392
  eleven : b = a+12 → x n/256 = 1348 ∧ slip x a b ≤ 239 ∧
    slip x a b + 16 ≤ x (a+1)%256
  twelve : b = a+13 → n = 576 ∧ x n/256 ≤ 1349 ∧
    slip x a b + (x n-1348*256) ≤ 352
  duration : b = a+12 ∨ b = a+13
  gain : 2832 + 256*(x n/256-1348) ≤ x b - 256*(x (a+1)/256)
  recovery : 2864 + 256*(x n/256-1348) ≤ x (b+2) - 256*(x (a+1)/256)
  drift : slip x a b ≤ 352
  stationary : PipeScroll.Entry x a b n → n = 576 ∧ x n/256 = 1348 ∧
    lost x b ≤ 13152 ∧ (b = a+13 → slip x a b ≤ 112)

theorem secondClock (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (finish : b+21 ≤ n-6) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (trace : Recovery.Trace x b 21 v f) (slow : v 2 ≤ 255) : SecondClock x a b n := by
  obtain ⟨lo,hi,_,loss,gain,second,_⟩ := reset21 candidate opening trace slow
  have rest := mono room.cap finish (by omega)
  have pre := candidate.2.2.1 s opening
  have impact := candidate.1.1
  have drift := candidate.1.2.1
  have pipe := room.pipe
  have time := room.room
  have brake := charge room.brake
  rw [show deficit stop 6 = 1936 by decide,show n-6+6=n by omega] at brake
  have lead : 2832 + 256*(x n/256-1348) ≤ x b - 256*(x (a+1)/256) := by omega
  have cost : lost x b + 640*(576-(n:Int)) + (x n-1348*256) ≤ 13392 := by
    unfold lost at loss rest brake ⊢
    omega
  refine ⟨?_,cost,?_,?_,by omega,lead,by omega,?_,?_⟩
  · unfold lost at cost pre; omega
  · unfold slip; omega
  · unfold lost at cost pre; unfold slip; omega
  · unfold lost at cost pre; unfold slip; by_cases early : b = a+12 <;> omega
  intro entry
  have still := entry.still room short candidate budget
  have five : Window x (n-6) 5 stop := fun i h ↦ room.brake i (by omega)
  have first := charge five
  rw [show deficit stop 5 = 1536 by decide,show n-6+5=n-1 by omega] at first
  unfold lost at first rest loss pre ⊢
  unfold slip
  by_cases early : b = a+12 <;> omega

/-- A second reset alone forces every linked drift update to lose
at most 352 subpixels. Even a net retreat of 97 is impossible. -/
theorem SecondClock.noRetreat (clock : SecondClock x a b n)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (lo : a+1 ≤ d) (hi : d < b) :
    x d - 96 ≤ x (d+1) ∧ ¬ BackMove x v d := by
  have time : b-(a+1) ≤ 15 := by have := clock.duration; omega
  have bound := clock.drift
  have quiet : ¬ FastFour x v (a+1) b := by
    intro fast
    have := steps.fastCost start time fast
    unfold slip at bound
    omega
  have pre := steps.interval start time quiet (Nat.le_refl _) lo (by omega)
  have post := steps.interval start time quiet (by omega : a+1 ≤ d+1) hi (Nat.le_refl _)
  unfold slip at bound
  refine ⟨by omega,fun back ↦ ?_⟩
  have := steps.backCost start time quiet (Nat.le_refl _) lo hi start back
  omega

/-- Before the first wall, price only the approach below pixel
468. A second reset forces release in pixel 479. -/
theorem SecondClock.firstWall (code : MotionCode rom) (wall : ImpedeBlock rom)
    (feet : ClearFeet rom) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (clock : SecondClock x a b n)
    (entry : PipeScroll.Entry x a b n) (right : x (a+1) < 469*256)
    (approach : Approach rom x a) (cap : ∀ t, a+1 ≤ t → t < b → x (t+1)-x t ≤ 256) :
    a = 200 ∧ b = 212 ∧ 119824 ≤ x (a+1) ∧
      479*256+16 ≤ x b ∧ x b < 480*256 := by
  obtain ⟨_,_,cost,twelve⟩ := clock.stationary entry
  have pre := candidate.2.2.1 s opening
  have hit := candidate.1.1
  have drift := candidate.1.2.1
  have duration := clock.duration
  have gain := clock.gain
  have pipe := (clock.stationary entry).2.1
  obtain ⟨one,two,_⟩ := approach.loss code wall feet cap (by omega)
  have limit := clock.drift
  unfold lost at pre cost
  unfold slip at limit one two twelve
  by_cases low : x (a+1) < 468*256 <;> omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.secondClock
#print axioms Speedrun.Warps.Skid.SecondClock.noRetreat
#print axioms Speedrun.Warps.Skid.SecondClock.firstWall
