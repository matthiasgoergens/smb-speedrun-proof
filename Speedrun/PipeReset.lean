import Speedrun.PipeRecovery
import Speedrun.SecondFoot

namespace Speedrun.Warps.Skid.PipeScroll
open Selector Offsets

/-- A reset on the second move costs at least 1,248 subpixels.
To make up the camera lead the drift needs eleven whole pixels.
The shifted recovery and the stationary pipe pixel then cost 48
more subpixels than even the last available frame can supply. -/
theorem resetCost (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (finish : b+26 ≤ n-6) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (still : x n/256 ≤ x (n-1)/256)
    (slow : SecondSlow rom x a b) :
    23600 ≤ 640*(n : Int) - 1348*256 := by
  obtain ⟨v,f,trace,reset,later⟩ := slow
  have gain : 11 ≤ x b/256 - x (a+1)/256 := by
    apply Int.le_of_not_gt
    intro h
    have := secondSpeedOfGain candidate trace (by omega)
    omega
  obtain ⟨air,long,calls⟩ := later gain
  have shifted : Recovery.Trace x (b+2) 24 (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) := by
    refine ⟨reset,fun i hi ↦ long.step (2+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 2 i]
    exact long.move (2+i) (by omega)
  have price := (tailPrice code shifted calls).1
  rw [show b+2+24 = b+26 by omega] at price
  have init := trace.start
  have accel : v 1 ≤ max (v 0) 0 + 456 := (trace.step 0 (by decide)).gain
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := trace.move 0 (by decide)
  have second : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := trace.move 1 (by decide)
  have pre := candidate.2.2.1 s opening
  obtain ⟨impact,cap,_,_⟩ := candidate.1
  have five : Window x (n-6) 5 stop := fun i h ↦ room.brake i (by omega)
  have brake := charge five
  have := room.room
  rw [show deficit stop 5 = 1536 by decide, show n-6+5 = n-1 by omega] at brake
  have tail := mono room.cap finish (by omega)
  have pipe := room.pipe
  unfold lost at pre tail brake price
  omega

/-- Supply the pixel observation directly or recover it from the
checked horizontal and vertical routines and parser trace. -/
def Entry (x : Nat → Int) (a b n : Nat) :=
  x n/256 ≤ x (n-1)/256 ∨
  ∃ scroll parser q, Code scroll ∧ Motion scroll ∧ PipeWindow.Crosses parser ∧
    Trace scroll parser x a b n q

theorem Entry.still (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (budget : PipeBudget x a b n)
    (entry : Entry x a b n) : x n/256 ≤ x (n-1)/256 := by
  rcases entry with still | ⟨_,_,_,code,move,gate,path⟩
  · exact still
  exact stationary code move gate room short candidate budget path

/-- The second recovery move can be checked without classifying
any drift contacts, even away from the first wall. -/
def Coverage (rom : ROM) (x : Nat → Int) (a b n : Nat) :=
  Entry x a b n ∧
    ((b+26 ≤ n-6 ∧ SecondSlow rom x a b) ∨ SecondFoot rom x a b ∨
     (RecoveryWindow rom x b ∧ (n ≤ 572 ∨ 976 ≤ slip x a b ∨ a+16 ≤ b)))

theorem Coverage.excluded (code : PairCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (finish : b+21 ≤ n-6) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (cover : Coverage rom x a b n) : False := by
  have still := cover.1.still room short candidate budget
  have blocked (time : b+26 ≤ n-6) (slow : SecondSlow rom x a b) : False := by
    have := resetCost code.movement room time candidate opening still slow
    omega
  rcases cover.2 with ⟨time,slow⟩ | foot | ⟨window,miss⟩
  · exact blocked time slow
  · obtain ⟨left,right,v,f,trace,hit,later⟩ := foot
    obtain ⟨_,_,_,early,_,_,_⟩ := (schedule candidate opening).2.2 left right
    have move := charge (recovery_window trace (k := 2) (by decide) (by decide))
    rw [show deficit Recovery.limit 2 = 1184 by decide] at move
    unfold lost at move
    have reset := hit.slow code.direction code.foot code.probe code.scroll code.head code.bump
      code.wall (secondProgress candidate trace left) (by omega)
    have := budget.1
    exact blocked (by omega) ⟨v,f,trace,reset,later⟩
  · have bound := limits code.movement room short finish candidate opening budget camera still window
    have := room.pipe
    unfold Limits at bound
    omega

end Speedrun.Warps.Skid.PipeScroll
#print axioms Speedrun.Warps.Skid.PipeScroll.resetCost
#print axioms Speedrun.Warps.Skid.PipeScroll.Coverage.excluded
