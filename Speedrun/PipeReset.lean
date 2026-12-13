import Speedrun.PipeRecovery
import Speedrun.SecondFoot

namespace Speedrun.Warps.Skid.PipeScroll
open Selector Offsets

/-- The longer trace is only required if the drift gains eleven pixels. -/
def ResetWindow (rom : ROM) (x : Nat → Int) (a b k : Nat) :=
  ∃ v f, Recovery.Trace x b 21 v f ∧ v 2 ≤ 255 ∧
    (11 ≤ x b/256 - x (a+1)/256 →
      ∃ air, Recovery.Trace x b (17+k) v f ∧
        TailCalls rom x (b+2) (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) air)

theorem resetBudget (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (lo : 6 ≤ k) (hi : k ≤ 9) (finish : b+(17+k) ≤ n-6)
    (candidate : FourTwo.Contender x a b) (still : x n/256 ≤ x (n-1)/256)
    (slow : ResetWindow rom x a b k) :
    a+12 ≤ b ∧ lost x b + 9744 + lateCost k ≤ 640*(n : Int) - 1348*256 := by
  obtain ⟨v,f,trace,reset,later⟩ := slow
  have gain : 11 ≤ x b/256 - x (a+1)/256 := by
    apply Int.le_of_not_gt
    intro h
    have := secondSpeedOfGain candidate trace (by omega)
    omega
  obtain ⟨air,long,calls⟩ := later gain
  have shifted : Recovery.Trace x (b+2) (15+k) (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) := by
    refine ⟨reset,fun i hi ↦ long.step (2+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 2 i]
    exact long.move (2+i) (by omega)
  have price := tailPriceAt code shifted calls lo hi
  rw [show b+2+(15+k) = b+(17+k) by omega] at price
  have init := trace.start
  have accel : v 1 ≤ max (v 0) 0 + 456 := (trace.step 0 (by decide)).gain
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := trace.move 0 (by decide)
  have second : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := trace.move 1 (by decide)
  obtain ⟨impact,cap,_,_⟩ := candidate.1
  have five : Window x (n-6) 5 stop := fun i h ↦ room.brake i (by omega)
  have brake := charge five
  have := room.room
  rw [show deficit stop 5 = 1536 by decide, show n-6+5 = n-1 by omega] at brake
  have tail := mono room.cap finish (by omega)
  have pipe := room.pipe
  unfold lost at tail brake price ⊢
  constructor <;> omega

/-- The original 26-move certificate misses by at least 48 subpixels. -/
theorem resetCost (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (finish : b+26 ≤ n-6) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (still : x n/256 ≤ x (n-1)/256)
    (slow : SecondSlow rom x a b) :
    23600 ≤ 640*(n : Int) - 1348*256 := by
  obtain ⟨time,cost⟩ := resetBudget (k := 9) code room (by decide) (by decide)
    finish candidate still slow
  have pre := candidate.2.2.1 s opening
  obtain ⟨impact,cap,_,_⟩ := candidate.1
  rw [show lateCost 9 = 1200 by decide] at cost
  unfold lost at pre cost
  omega

/-- With only 23 moves a first-wall impact must be below pixel 468,
yet even a single drift step of 32 subpixels would cost too much. -/
theorem shortReset (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (lo : 6 ≤ k) (hi : k ≤ 8) (finish : b+(17+k) ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (still : x n/256 ≤ x (n-1)/256) (slow : ResetWindow rom x a b k) :
    k ≤ 7 ∧ n = 576 ∧ b = a+12 ∧ slip x a b ≤ 96 ∧
    (k = 7 → slip x a b ≤ 16) ∧ (x (a+1) < 469*256 → x (a+1) < 468*256) := by
  obtain ⟨time,cost⟩ := resetBudget code room lo (by omega) finish candidate still slow
  have pre := candidate.2.2.1 s opening
  obtain ⟨impact,cap,_,_⟩ := candidate.1
  unfold lost at pre cost
  unfold slip
  have costs : 1056 ≤ lateCost k ∧ (k = 7 → lateCost k = 1136) ∧
      (k = 8 → lateCost k = 1184) := by
    unfold lateCost
    repeat
      first | omega | split
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro near
  by_cases early : a ≤ 199 <;> omega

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
     (∃ k, 6 ≤ k ∧ k ≤ 8 ∧ b+(17+k) ≤ n-6 ∧ ResetWindow rom x a b k ∧
       (k = 8 ∨ (x (a+1) < 469*256 ∧ DriftEvidence rom x a b ∧
         (x (a+1) < 468*256 → x (a+1+1) - x (a+1) ≤ 32)))) ∨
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
  rcases cover.2 with ⟨time,slow⟩ | foot | ⟨k,lo,hi,time,slow,path⟩ | ⟨window,miss⟩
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
  · obtain ⟨last,_,duration,loss,_,near⟩ :=
      shortReset code.movement room short lo hi time candidate opening still slow
    rcases path with long | ⟨wall,cap,first⟩
    · omega
    have := first (near wall)
    have cap := cap.limit code.movement code.wall candidate opening
    have step := slipAt (t := a+1) cap (by omega) (by omega)
    omega
  · have bound := limits code.movement room short finish candidate opening budget camera still window
    have := room.pipe
    unfold Limits at bound
    omega

end Speedrun.Warps.Skid.PipeScroll
#print axioms Speedrun.Warps.Skid.PipeScroll.shortReset
#print axioms Speedrun.Warps.Skid.PipeScroll.resetCost
#print axioms Speedrun.Warps.Skid.PipeScroll.Coverage.excluded
