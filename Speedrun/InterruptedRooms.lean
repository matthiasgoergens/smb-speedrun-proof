import Speedrun.LowerJump
import Speedrun.TopRelaunch

namespace Speedrun.Warps.Skid
open Selector

/-- Attach observations to the same recovery sequence that supplies
the speed bounds. Only a qualifying pair inside the wall needs a
classification. A top relaunch needs only the abstract
21-update recovery bound already present in Contender. -/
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

/-- Extra whole pixels at the pipe also require more camera travel.
The last inequality charges fractional overshoot as well. -/
def PipeBudget (x : Nat → Int) (a b n : Nat) :=
  let extra := x n / 256 - 1348
  let k := (b : Int) - a - 1
  572 ≤ n ∧ extra + (576 - (n : Int)) ≤ 4 ∧ 8 + extra ≤ k ∧
    384*k + slip x a b + (x n - 1348*256) + 640*(576 - (n : Int)) ≤ 6048

theorem pipeBudget (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (finish : b+21 ≤ n-6) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256) :
    PipeBudget x a b n := by
  have first := candidate.2.2.1 s opening
  obtain ⟨hit,pushes,_,_,_,_,_,_,v,f,trace,_⟩ := candidate.1
  obtain ⟨gain,loss⟩ := Offsets.pairedRecovery trace
  have brake := Offsets.charge room.brake
  have := room.room
  rw [show Offsets.deficit Offsets.stop 6 = 1936 by decide,
    show n-6+6 = n by omega] at brake
  have tail := Offsets.mono room.cap finish (by omega)
  have := room.pipe
  unfold Offsets.lost at first loss brake tail
  have ticks : 8 + (x n / 256 - 1348) ≤ (b : Int) - a - 1 := by omega
  unfold PipeBudget slip
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.interruptedRooms

namespace Speedrun.Warps.AnyPercent
open Skid

/-- Without the detailed drop trace, charge only the initial
50-update window in the room model. This still rules out a second
frame rule on the direct route. -/
theorem searchBound (d : Direct axe) (covered : Covered d)
    (tunnel : Wall.Tunnel d.runOne) (castle : CastleRoute d.last)
    (path : FourTwo.Search d.runFour count x) : 17844 ≤ axe := by
  have := remaining_budget covered
  have := Wall.split tunnel d.toFour
  obtain ⟨_,journey⟩ := castle
  have last : 2644 ≤ d.last := CastlePath.lower journey
  apply Nat.le_of_not_lt
  intro fast
  obtain ⟨n,_,_,_,_,room,roof,time⟩ := path
  have := Roof.lower roof
  obtain ⟨_,grid,lo,hi⟩ := d.toEight
  obtain ⟨lead,series,scroll⟩ := room.series
  obtain ⟨_,cost,empty,unused⟩ := FreezeSearch.locate series (fun i h ↦ room.cap i (by omega))
  clear unused
  have first := Offsets.charge room.opening
  rw [show Offsets.deficit Offsets.drop 50 = 17632 by decide,Nat.zero_add] at first
  have pos := room.start
  have brake := Offsets.charge room.brake
  have size := room.room
  rw [show Offsets.deficit Offsets.stop 6 = 1936 by decide,
    show n-6+6 = n by omega] at brake
  have pipe := room.pipe
  unfold Offsets.lost at first cost brake
  omega

/-- Even without classifying a single wall contact, the search can
save at most one frame rule. The enabled tick excludes lag. -/
theorem earlierCard (d : Direct axe) (covered : Covered d)
    (tunnel : Wall.Tunnel d.runOne) (castle : CastleRoute d.last)
    (path : FourTwo.Search d.runFour count x) (opening : Drop.Opening x s)
    (improve : axe < 17865) :
    17844 ≤ axe ∧ 1047 ≤ d.runFour ∧ d.runFour ≤ 1051 ∧
    1870 ≤ d.warpFour ∧ d.warpFour < 1891 ∧
    ∀ tick : Nat, (tick + 1) % 21 = 19 →
      542 + d.runFour + 48 + 27 + 48 + 154 ≤ tick + 4 →
      tick + 4 ≤ d.warpFour → tick = 1866 := by
  have := remaining_budget covered
  have := Wall.split tunnel d.toFour
  obtain ⟨_,journey⟩ := castle
  have last : 2644 ≤ d.last := CastlePath.lower journey
  obtain ⟨_,a,b,n,_,finish,time,room,camera,candidate,_⟩ :=
    FourTwo.contenderCamera path d.toEight (by omega)
  obtain ⟨_,grid,lo,hi⟩ := d.toEight
  have bound := (pipeBudget room (by omega) finish candidate opening camera).1
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro tick phase before elapsed
  omega

/-- Keep the other direct splits but allow a 4-2 search with no
coverage assumption or detailed recovery calls. A faster axe requires
one and the same candidate to evade every room certificate. -/
theorem fasterUncovered (code : PairCode rom) (side : TopCode rom)
    (floor : BandCode rom) (brick : LowerHeadCode rom) (clear : TopGeometry rom)
    (d : Direct axe) (covered : Covered d) (tunnel : Wall.Tunnel d.runOne)
    (castle : CastleRoute d.last) (path : FourTwo.Search d.runFour count x)
    (opening : Drop.Opening x s) (improve : axe < 17865) :
    count = 1 ∧ d.warpFour < 1891 ∧ ∃ a b n, 50 ≤ a ∧
      b+21 ≤ n-6 ∧ n+475 ≤ d.runFour ∧ FreezeSearch.Room x n count ∧
      x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 ∧
      FourTwo.Contender x a b ∧ PipeBudget x a b n ∧ ¬ Interrupted rom x a b ∧
      ¬ SecondCoverage rom x a b ∧ ¬ PairCoverage rom x a b ∧
      ¬ FreezeSearch.Protected x b := by
  have fast := (earlierCard d covered tunnel castle path opening improve).2.2.2.2.1
  obtain ⟨one,a,b,n,start,finish,time,room,camera,candidate,unprotected⟩ :=
    FourTwo.contenderCamera path d.toEight fast
  obtain ⟨_,_,lo,hi⟩ := d.toEight
  have short : n ≤ 576 := by omega
  obtain ⟨_,_,_,index⟩ := code.bump.index
  exact ⟨one,fast,a,b,n,start,finish,time,room,camera,candidate,
    pipeBudget room short finish candidate opening camera,
    fun h ↦ h.excluded code side floor brick clear room short candidate opening,
    fun h ↦ h.excluded code side floor index candidate opening,
    fun h ↦ h.excluded code room short candidate opening,unprotected⟩

/-- Relax the global model by allowing the direct itinerary to
use an unclassified main-room search in 4-2. -/
def OpenFour (ws : List Nat) (axe : Nat) :=
  Model ws axe ∨ (ws = target ∧ ∃ d : Direct axe, ∃ count x,
    Covered d ∧ Wall.Tunnel d.runOne ∧ CastleRoute d.last ∧
    FourTwo.Search d.runFour count x)

theorem openFourBound (run : OpenFour ws axe) :
    17844 ≤ axe ∧ (axe ≤ 17865 → ws = target) := by
  rcases run with model | ⟨order,d,_,_,covered,tunnel,castle,path⟩
  · obtain ⟨lower,tie⟩ := minimum model
    exact ⟨by omega,fun _ ↦ tie (by omega)⟩
  exact ⟨searchBound d covered tunnel castle path,fun _ ↦ order⟩

end Speedrun.Warps.AnyPercent
#print axioms Speedrun.Warps.AnyPercent.openFourBound
#print axioms Speedrun.Warps.AnyPercent.earlierCard
#print axioms Speedrun.Warps.AnyPercent.fasterUncovered
