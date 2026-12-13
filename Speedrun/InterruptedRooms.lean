import Speedrun.LowerJump
import Speedrun.TopRelaunch

namespace Speedrun.Warps.Skid
open Selector

/-- Attach observations to the same recovery sequence that supplies
the speed bounds. Only a qualifying pair inside the wall needs a
classification. A top relaunch needs no recovery sequence. -/
def Interrupted (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  (TopInterruption rom x a b ∨
  ∃ v f air, Sequence rom x b v f air ∧
    ((TerminalCoverage rom x a b ∧
      (TopContact rom (x (b+2)) (v 2) ∨ FeetContact rom (x (b+2)) (v 2))) ∨
    ∀ i, 1 ≤ i → i ≤ 9 → AirPair v f air i →
      (∀ j ≤ i+1, 474*256 ≤ x (b+j) ∧ x (b+j) < 488*256) →
      PairContact rom x b v i ∨ LowerPair rom x b v i))

theorem Interrupted.excluded (code : PairCode rom) (side : TopCode rom)
    (floor : BandCode rom) (brick : LowerHeadCode rom) (clear : TopGeometry rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (cover : Interrupted rom x a b) : False := by
  obtain ⟨left,right,top | ⟨v,f,air,seq,cases⟩⟩ := cover
  · exact top.excluded side code.wall code.probe clear floor candidate opening left right
  obtain ⟨i,w⟩ := escape code side floor room short candidate opening left right seq
  rcases cases with ⟨fall,hit⟩ | pairs
  · exact (w.second hit).2 fall
  rcases pairs i w.time.1 w.time.2 w.fast w.placement with ordinary | lower
  · exact w.unclassified ordinary
  exact w.noLowerPair code brick lower

theorem interruptedRooms (code : PairCode rom) (side : TopCode rom)
    (floor : BandCode rom) (brick : LowerHeadCode rom) (clear : TopGeometry rom)
    (path : FourTwo.Search ticks count x) (opening : Drop.Opening x s)
    (cover : count = 1 → ∀ a b, 50 ≤ a → b+21+6+475 ≤ ticks →
      FourTwo.Contender x a b → Interrupted rom x a b ∨
        SecondCoverage rom x a b ∨ PairCoverage rom x a b ∨ FreezeSearch.Protected x b) :
    FourTwo.Rooms ticks := by
  by_cases slow : 1052 ≤ ticks
  · exact FourTwo.attainable slow
  obtain ⟨_,_,_,index⟩ := code.bump.index
  apply secondRooms code side floor index path opening
  intro one a b start finish candidate
  rcases cover one a b start finish candidate with trace | other
  · obtain ⟨n,_,_,_,_,room,roof,time⟩ := path
    have := Roof.lower roof
    exact (trace.excluded code side floor brick clear room (by omega) candidate opening).elim
  exact other

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.interruptedRooms
