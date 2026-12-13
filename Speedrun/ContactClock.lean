import Speedrun.ClassifiedRun
import Speedrun.MainWitness

namespace Speedrun.Warps.WorldStore
open AnyPercent Skid World11

/-- The room-local classification does not depend on how much time
was spent in other levels. It only concerns the actual pipe tick. -/
def RoomCoverage (rom : Selector.ROM) (x : Nat → Int) (n count : Nat) :=
  n ≤ 576 → count = 1 → ∀ a b, 50 ≤ a → b+21 ≤ n-6 →
    x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 →
    FourTwo.Contender x a b → PipeBudget x a b n → ContactEvidence rom x a b n

structure ContactCode (rom : Selector.ROM) : Prop where
  pair : PairCode rom
  side : TopCode rom
  floor : BandCode rom
  brick : LowerHeadCode rom
  clear : TopGeometry rom
  gate : FootGate rom
  loop : Side.Code rom
  column : ColumnCode rom
  gravity : PlayerGravity rom
  coin : CoinGate rom

theorem RoomCoverage.lower (code : ContactCode rom)
    (room : FreezeSearch.RoomWith x (FreezeSearch.MotionPrefix x) n count)
    (opening : Drop.Opening x s) (cover : RoomCoverage rom x n count) : 577 ≤ n := by
  apply Nat.le_of_not_gt
  intro short
  have early : n ≤ 576 := by omega
  have r := room.projectMotion opening early
  obtain ⟨one,a,b,start,finish,camera,candidate,fail⟩ := FourTwo.roomContender r early
  have budget := pipeBudget r early finish candidate opening camera
  exact ContactEvidence.excluded code.pair code.side code.floor code.brick code.clear
    code.gate code.loop code.column code.gravity code.coin r early opening finish camera
    candidate budget fail (cover early one a b start finish camera candidate budget)

/-- Record both actual room lengths, retaining the castle itinerary.
The segment may spend additional updates outside the two rooms. -/
structure TimedRooms (rom : Selector.ROM) (d : Direct axe)
    (x : Nat → Int) (main roof : Nat) (rooms : List CastlePath.Room) : Prop where
  covered : Covered d
  tunnel : Wall.Tunnel d.runOne
  castle : CastlePath.Journey .start d.last rooms
  path : ∃ count s, FreezeSearch.RoomWith x (FreezeSearch.MotionPrefix x) main count ∧
    Drop.Opening x s ∧ RoomCoverage rom x main count
  exit : ∃ y v t, Roof.Path y v t roof
  total : main+roof ≤ d.runFour

def ExactSplits (d : Direct axe) :=
  d.first = 1942 ∧ d.warpOne = 2037 ∧ d.four = 2061 ∧ d.warpFour = 1891 ∧
  d.eight = 3046 ∧ d.two = 2143 ∧ d.three = 2101 ∧ d.last = 2644

/-- The same clock conclusion applies to any reason for excluding
the earlier 4-2 card, including vine and late-warp bounds. -/
structure TieClock (d : Direct axe) : Prop where
  splits : ExactSplits d
  first : 1273 ≤ d.runOne ∧ d.runOne ≤ 1293
  second : 1052 ≤ d.runFour ∧ d.runFour ≤ 1072
  one : Takes 19 3 (542+d.runOne+48) d.warpOne 2034
  four : Takes 19 4 (542+d.runFour+48+27+48) d.warpFour 1887

theorem directSchedule {d : Direct axe} (covered : Covered d) (tunnel : Wall.Tunnel d.runOne)
    (journey : CastlePath.Journey .start d.last rooms) (cost : 1052 ≤ d.runFour) :
    17865 ≤ axe ∧ (axe = 17865 → TieClock d ∧ rooms = CastlePath.itinerary .start) := by
  have before := normal_optimal.2 _ d.opening
  have first := Wall.split tunnel d.toFour
  have four := four_one d.firstCastle
  obtain ⟨_,grid,lo,hi⟩ := d.toEight
  obtain ⟨_,level,_,gridA,loA,hiA⟩ := d.secondCastle
  have eight := eight_one level
  have two := eight_two_split covered
  obtain ⟨_,pole,finish,_,gridC,loC,hiC⟩ := d.hammer
  have three := Hammer.no_improvement pole finish
  have last : 2644 ≤ d.last := CastlePath.lower journey
  have total := d.elapsed
  refine ⟨by omega,?_⟩
  intro tie
  have stages : ExactSplits d := by unfold ExactSplits; omega
  have runOne : 1273 ≤ d.runOne := by
    rcases tunnel with path | roof | bonus
    · exact Wall.lower path
    · exact Ceiling.lower roof
    exact Turn.lower (.inr bonus)
  obtain ⟨_,gridOne,loOne,hiOne⟩ := d.toFour
  refine ⟨⟨stages,by omega,by omega,⟨d.toFour,?_⟩,⟨d.toEight,?_⟩⟩,
    CastlePath.forced journey (by change d.last ≤ 2644; omega)⟩
  all_goals intro t align enough fits; omega

theorem originalTie {d : Direct 17865} (covered : Covered d) (tunnel : Wall.Tunnel d.runOne)
    (journey : CastlePath.Journey .start d.last rooms) (path : FourTwo.Rooms d.runFour) :
    TieClock d ∧ rooms = CastlePath.itinerary .start :=
  (directSchedule covered tunnel journey (FourTwo.lower path)).2 rfl

theorem TimedRooms.bound {d : Direct axe} (code : ContactCode rom)
    (run : TimedRooms rom d x main roof rooms) :
    577 ≤ main ∧ 475 ≤ roof ∧ 17865 ≤ axe ∧
      (axe = 17865 → ExactSplits d ∧ rooms = CastlePath.itinerary .start ∧
        1052 ≤ d.runFour ∧ d.runFour ≤ 1072 ∧ main ≤ 597 ∧ roof ≤ 495) := by
  obtain ⟨count,s,room,op,coverage⟩ := run.path
  obtain ⟨y,v,t,path⟩ := run.exit
  have a := coverage.lower code room op
  have b := Roof.lower path
  have time := run.total
  obtain ⟨lower,tied⟩ := directSchedule run.covered run.tunnel run.castle (by omega)
  refine ⟨a,b,lower,?_⟩
  intro tie
  obtain ⟨clock,order⟩ := tied tie
  obtain ⟨lo,hi⟩ := clock.second
  exact ⟨clock.splits,order,lo,hi,by omega,by omega⟩

def edited : Direct 17865 :=
  { referenceSplits with runFour := 588+475, toEight := ⟨1887,by decide,by decide,by decide⟩ }

theorem editedRooms (rom : Selector.ROM) :
    TimedRooms rom edited MainWitness.pos 588 475 (CastlePath.itinerary .start) := by
  obtain ⟨rooms,path⟩ := castle_ref.route
  have eq := CastlePath.forced path (by decide)
  subst rooms
  exact ⟨covered_reference,.inl Wall.reference,path,
    ⟨1,Drop.play,MainWitness.room,MainWitness.opening,fun early ↦ (by omega)⟩,
    ⟨_,_,_,Roof.witness⟩,by decide⟩

variable {step : Nat → Nat → Nat → Prop}

/-- Supply the replayed rooms even for the earlier, clock-conditional
classification. Its early card would need tick 1866, whereas the
edited route uses tick 1887. -/
theorem editedMotion (rom : Selector.ROM) (one : step 1 4 2816) (four : step 4 8 768) :
    MotionRun rom step target [2816,768] 17865 := by
  have data := editedRooms rom
  refine ⟨.via one (.via four .axe),fun h ↦ (h rfl).elim,fun _ ↦
    .inr ⟨edited,1,MainWitness.pos,Drop.play,data.covered,data.tunnel,⟨_,data.castle⟩,
      ⟨588,475,_,_,_,MainWitness.room,Roof.witness,data.total⟩,MainWitness.opening,?_⟩⟩
  intro clock
  have bad := clock.four.2 1887 (by decide) (by decide) (by decide)
  contradiction

/-- Retain detours, but require a direct completion to supply its own
two room witnesses. There is no interval alternative here. -/
def TimedRun (rom : Selector.ROM) (step : Nat → Nat → Nat → Prop)
    (ws es : List Nat) (axe : Nat) :=
  Log step 1 ws es ∧
  (ws ≠ target → Charge ws axe ∨ Aggregate.Walk ws axe 4587) ∧
  (ws = target → ∃ (d : Direct axe), ∃ x main roof rooms, TimedRooms rom d x main roof rooms)

theorem timedOptimal (ok : Sound step) (one : step 1 4 2816) (four : step 4 8 768)
    (code : ContactCode rom) :
    TimedRun rom step target [2816,768] 17865 ∧
    ∀ ws es axe, TimedRun rom step ws es axe → 17865 ≤ axe ∧
      (axe = 17865 → ws = target ∧ (∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) ∧
        ∃ (d : Direct axe), ∃ x main roof, TimedRooms rom d x main roof (CastlePath.itinerary .start) ∧
          ExactSplits d ∧ 577 ≤ main ∧ 475 ≤ roof ∧ main+roof ≤ 1072) := by
  refine ⟨⟨.via one (.via four .axe),fun h ↦ (h rfl).elim,fun _ ↦
    ⟨_,_,_,_,_,editedRooms rom⟩⟩,?_⟩
  intro ws es axe run
  by_cases direct : ws = target
  · obtain ⟨d,x,main,roof,rooms,data⟩ := run.2.2 direct
    obtain ⟨a,b,lower,tied⟩ := data.bound code
    refine ⟨lower,fun tie ↦ ?_⟩
    obtain ⟨exactTime,rfl,_,limit,_⟩ := tied tie
    subst ws
    exact ⟨rfl,run.1.targetEdges ok,d,x,main,roof,data,exactTime,a,b,Nat.le_trans data.total limit⟩
  have off : Model step ws es axe := ⟨run.1,run.2.1,fun h ↦ (direct h).elim⟩
  obtain ⟨lower,tie⟩ := minimum ok off
  exact ⟨lower,fun h ↦ (direct (tie h).1).elim⟩

#print axioms originalTie
#print axioms RoomCoverage.lower
#print axioms TimedRooms.bound
#print axioms editedRooms
#print axioms editedMotion
#print axioms timedOptimal
end Speedrun.Warps.WorldStore
