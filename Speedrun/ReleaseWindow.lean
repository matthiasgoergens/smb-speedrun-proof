import Speedrun.ReleaseCap
import Speedrun.ShallowRelease
import Speedrun.EdgeDirection
import Speedrun.LateGate

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

/-- The two small moves must put the third one in pixel 469. -/
theorem EdgeCase.excluded (code : DriftCode rom) (feet : ClearFeet rom)
    (transfer : FootDirection rom) (edge : EdgeCase x a b)
    (path : EdgeDirection rom x a) : False := by
  obtain ⟨time,lo,hi,first,one,second,two,_,_,rest⟩ := edge
  have step : 241 ≤ x (a+4)-x (a+3) ∧ x (a+4)-x (a+3) ≤ 256 :=
    rest (a+3) (by omega) (by omega)
  exact path.excluded code feet transfer second (by omega) step.1 (by omega) (by omega)

/-- Check only a separated pair or a linked change of direction,
according to which event the drift exhibits. -/
def SmallLoss (rom : Selector.ROM) (x : Nat → Int) (a b : Nat) :=
  slip x a b ≤ 463 →
    ((∃ i j, RestartGate x a b i j) →
      Spanned rom x a b ∨ Restarted rom x a b ∨ EarlyLanding rom x a b) ∧
    (EdgeCase x a b → EdgeDirection rom x a)

theorem SmallLoss.bound (code : DriftCode rom) (feet : ClearFeet rom)
    (transfer : FootDirection rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (motion : MotionPrefix x a b) (left : 466*256 ≤ x (a+1)) (right : x (a+1)<469*256)
    (approach : x (a+1)<468*256 → Approach rom x a)
    (len : a+10 ≤ b) (check : SmallLoss rom x a b) : 464 ≤ slip x a b := by
  apply Int.le_of_not_gt
  intro low
  obtain ⟨pair,edge⟩ := check (by omega)
  rcases lateGate code feet opening candidate motion right approach len (by omega) with gate | narrow
  · rcases pair gate with flight | restart | landing
    · exact flight.excluded code start opening candidate
    · exact restart.excluded code
    have := (Skid.shortlist candidate opening).1
    exact (landing.project code left right (by omega) (by omega)).excluded code
  exact narrow.excluded code feet transfer (edge narrow)

/-- Either drift length leaves exactly the minimum roof time for
an earlier card. Positions refer to the recorded room clock. -/
def FinalWindow (x : Nat → Int) (n a b : Nat) :=
  n = 576 ∧ (x n/256 = 1348 ∨ (x n/256 = 1349 ∧ x b < 478*256)) ∧
    a = 200 ∧ 468*256 ≤ x (a+1) ∧
    464 ≤ slip x a b ∧ DriftCapAt x a b ∧ 478*256 ≤ x (b+2) ∧
    ((b = 212 ∧ 477*256+160 ≤ x b ∧ x b < 478*256+48 ∧ slip x a b ≤ 607) ∨
     (b = 213 ∧ 478*256+96 ≤ x b ∧ x b < 479*256 ∧ slip x a b ≤ 671))

def SecondProbe (rom : Selector.ROM) (x v : Int) :=
  TopContact rom x v ∨ FeetContact rom x v ∨
    ∃ u w air, LowerState.topFall u ∧ Nonempty (LowerUpdate rom u w air) ∧
      TopFollow rom w x v

/-- At recovery move two, check a contact only if the player is
still before pixel 478. Either supply the contact directly or link
the two updates from the top row. -/
def SecondCheck (rom : Selector.ROM) (x : Nat → Int) (b : Nat) :=
  474*256 ≤ x (b+2) → x (b+2) < 478*256 →
    ∃ v f, Recovery.Trace x b 21 v f ∧
      SecondProbe rom (x (b+2)) (v 2)

theorem SecondCheck.reach (code : DriftCode rom) (candidate : FourTwo.Contender x a b)
    (left : 466*256 ≤ x (a+1)) (distance : x b/256 - x (a+1)/256 ≤ 10)
    (check : SecondCheck rom x b) : 478*256 ≤ x (b+2) := by
  apply Int.le_of_not_gt
  intro near
  obtain ⟨_,_,_,_,_,_,_,_,_,_,trace,_⟩ := candidate.1
  have low := secondProgress candidate trace left
  obtain ⟨v,f,run,obs⟩ := check low near
  have fast := secondSpeedOfGain candidate run distance
  have hit : TopContact rom (x (b+2)) (v 2) ∨ FeetContact rom (x (b+2)) (v 2) := by
    rcases obs with side | foot | ⟨_,_,_,start,⟨step⟩,next⟩
    · exact .inl side
    · exact .inr foot
    exact next.contact code.pair start step
  rcases hit with top | foot
  · have := top.slow code.side code.pair.wall low near
    omega
  have := foot.slow code.pair.direction code.pair.foot code.pair.probe code.pair.scroll
    code.pair.head code.pair.bump code.pair.wall low (by omega)
  omega

theorem finalWindow (code : DriftCode rom) (feet : ClearFeet rom)
    (room : Room x n count) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x a b) (motion : MotionPrefix x a b)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (budget : PipeBudget x a b n) (short : n ≤ 576)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1)<469*256)
    (approach : x (a+1)<468*256 → Approach rom x a)
    (tail : PipeScroll.FullTail rom x a b n)
    (window : Shallow x n a b) (loss : 464 ≤ slip x a b)
    (check : SecondCheck rom x b) : FinalWindow x n a b := by
  have start := room.start
  have pipe := room.pipe
  have travel := mono room.cap (Nat.zero_le n) (Nat.le_refl n)
  have first := candidate.2.2.1 s opening
  obtain ⟨hit,drift,_,_,_,_,_,_,v,f,trace,_⟩ := candidate.1
  obtain ⟨early,len,_,cost,_,cases,_⟩ := window
  have price := tail.price code.pair.movement room short candidate budget (by unfold lost at travel; omega)
  have gain := (pairedRecovery trace).1
  have two := charge (recovery_window trace (k := 2) (by decide) (by decide))
  rw [show deficit Recovery.limit 2 = 1184 by decide] at two
  unfold lost at first price two
  have cap := releaseCap motion (by omega) cost (by unfold slip; omega) drift
  have distance : x b/256 - x (a+1)/256 ≤ 10 := by
    apply Int.le_of_not_gt
    intro steps
    have far : 477*256 ≤ x b := by omega
    have earlyColumn : x (a+1) < 467*256+64 := by
      unfold slip at loss
      omega
    have := ((approach (by omega)).loss code.pair.movement code.pair.wall feet cap
      (by omega)).2.1 earlyColumn
    unfold slip at this
    omega
  have far := check.reach code candidate left distance
  have late : 200 ≤ a := by
    apply Nat.le_of_not_gt
    intro before
    have := ((approach (by omega)).loss code.pair.movement code.pair.wall feet cap
      (by omega)).2.1 (by omega)
    unfold slip at this
    omega
  unfold FinalWindow
  refine ⟨?_,?_,?_,?_,loss,cap,far,?_⟩
  all_goals unfold slip at loss
  all_goals try unfold slip
  all_goals by_cases low : x (a+1) < 468*256 <;> omega

#print axioms SmallLoss.bound
#print axioms finalWindow
end Speedrun.Warps.WorldStore
