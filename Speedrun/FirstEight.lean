import Speedrun.RecordedRun
import Speedrun.NextDrift

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

/-- The first clock allowed by the short recovery trace leaves
at most 207 subpixels of slack, regardless of impact time. -/
theorem firstEightBudget (room : Room x n count)
    (candidate : FourTwo.Contender x a b)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (budget : PipeBudget x a b n) (limits : PipeScroll.Limits x a b n)
    (early : (n:Int) ≤ 573 + (x n/256 - 1348)) :
    (n:Int) = 573 + (x n/256 - 1348) ∧
      ((b:Int)-a-1 = 8+(x n/256-1348) ∧ slip x a b ≤ 207 ∨
       (b:Int)-a-1 = 9+(x n/256-1348) ∧ slip x a b ≤ 192) := by
  have := room.pipe
  obtain ⟨_,avg,_,_,_,_,_,_,v,f,trace,_⟩ := candidate.1
  have := (pairedRecovery trace).1
  unfold PipeBudget at budget
  unfold PipeScroll.Limits at limits
  unfold slip at *
  omega

/-- A restricted check for the earliest room clock only. No case
analysis of later drifts or geometry before impact is required. -/
def FirstEight (rom : Selector.ROM) (x : Nat → Int) (n a b : Nat) :=
  n ≤ 576 → (n:Int) ≤ 573 + (x n/256 - 1348) →
    463*256 ≤ x (a+1) ∧ x (a+1) < 471*256 ∧ PipeScroll.Entry x a b n ∧
    PipeScroll.RecoveryWindow rom x b ∧ ProbeSeries rom x a (a+1)

private theorem noTightStart (code : DriftCode rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (motion : MotionPrefix x a b) (left : 463*256 ≤ x (a+1)) (right : x (a+1) < 471*256)
    (probes : ProbeSeries rom x a (a+1)) : 224 ≤ slip x a b := by
  apply Int.le_of_not_gt
  intro tight
  have time := candidate.1.2.2.1
  have path : EightPassage rom x a b :=
    ⟨a+1,by omega,by omega,.inr ⟨rfl,.inr (by omega),left,right⟩,probes⟩
  have eight := path.project code.toContactCode code.air code.strip code.passage opening candidate motion
  exact eight.excluded code.toContactCode code.air code.strip code.offset start opening candidate motion

theorem firstEightLower (code : DriftCode rom)
    (room : RoomWith x (fun a b ↦ MotionPrefix x a b ∧ FirstEight rom x n a b) n count)
    (opening : Drop.Opening x s) (short : n ≤ 576) :
    574 + (x n/256 - 1348) ≤ (n:Int) := by
  apply Int.le_of_not_gt
  intro early
  obtain ⟨one,r,a,b,start,finish,camera,candidate,_,motion,check⟩ := room.recorded opening short
  obtain ⟨left,right,entry,recovery,probes⟩ := check short (by omega)
  have budget := pipeBudget r short finish candidate opening camera
  have limits := PipeScroll.limits code.pair.movement r short finish candidate opening budget
    camera (entry.still r short candidate budget) recovery
  have bound := firstEightBudget r candidate camera budget limits (by omega)
  have := noTightStart code r.start opening candidate motion left right probes
  omega

theorem firstEightFour (code : DriftCode rom)
    (room : RoomWith x (fun a b ↦ MotionPrefix x a b ∧ FirstEight rom x n a b) n count)
    (opening : Drop.Opening x s) (roof : Roof.Path y v t m)
    (total : n+m ≤ ticks) (early : ticks ≤ 1051) :
    1049 + (x n/256-1348) ≤ (ticks:Int) ∧ x n/256 ≤ 1350 := by
  have := Roof.lower roof
  have := firstEightLower code room opening (by omega)
  omega

/-- At the next clock the first eight probes need only be covered
when the whole drift loses at most 223. The result identifies the
two lengths that still need a different collision argument. -/
theorem nextEightWindow (code : DriftCode rom) (room : Room x n count)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (motion : MotionPrefix x a b) (left : 463*256 ≤ x (a+1)) (right : x (a+1) < 471*256)
    (finish : b+21 ≤ n-6) (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (entry : PipeScroll.Entry x a b n) (recovery : PipeScroll.RecoveryWindow rom x b)
    (probes : slip x a b ≤ 223 → ProbeSeries rom x a (a+1))
    (early : n ≤ 576) (clock : (n:Int) = 574 + (x n/256 - 1348)) :
    MissLimits x a b ∧ 224 ≤ slip x a b ∧
      (((b:Int)-a-1 = 9+(x n/256-1348) ∧ slip x a b ≤ 463) ∨
       ((b:Int)-a-1 = 10+(x n/256-1348) ∧ slip x a b ≤ 448)) := by
  have budget := pipeBudget room early finish candidate opening camera
  have limits := PipeScroll.limits code.pair.movement room early finish candidate opening budget
    camera (entry.still room early candidate budget) recovery
  have loss : 224 ≤ slip x a b := by
    apply Int.le_of_not_gt
    intro tight
    have := noTightStart code room.start opening candidate motion left right (probes (by omega))
    omega
  have := room.pipe
  obtain ⟨_,_,_,_,_,_,_,_,v,f,trace,_⟩ := candidate.1
  have := (pairedRecovery trace).1
  unfold PipeBudget at budget
  unfold PipeScroll.Limits at limits
  refine ⟨missLimits candidate opening motion ?_,?_⟩ <;> unfold slip at * <;> omega

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.firstEightLower
#print axioms Speedrun.Warps.WorldStore.firstEightFour
#print axioms Speedrun.Warps.WorldStore.nextEightWindow
