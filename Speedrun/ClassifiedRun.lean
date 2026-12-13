import Speedrun.GlobalClocks
import Speedrun.DriftRoom

namespace Speedrun.Warps.WorldStore
open AnyPercent Skid

/-- Only request contact evidence for a competitive set of clocks and
a candidate that reaches the pipe with enough camera lead. -/
def Classified (rom : Selector.ROM) (d : Direct axe) (x : Nat → Int) (count : Nat) :=
  FastClocks d → count = 1 → ∀ a b n, 50 ≤ a → b+21 ≤ n-6 → n+475 ≤ d.runFour →
    FreezeSearch.Room x n count →
    x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 →
    FourTwo.Contender x a b → PipeBudget x a b n →
    ArcCoverage rom x a b ∨ ClearRise rom x a b ∨ RiseCoverage rom x a b ∨
      JumpCoverage rom x a b ∨ ResetCoverage rom x a b n ∨ ShortPush rom x a b ∨
      EntryCrossing rom x a b ∨ FootExclusion rom x a b ∨ RapidCoverage rom x a b ∨
      RapidReset rom x a b n ∨ Interrupted rom x a b ∨ SecondCoverage rom x a b ∨
      PairTrace rom x a b n ∨ WallDescent rom x a b n ∨
      PipeScroll.Coverage rom x a b n ∨ FreezeSearch.Protected x b

/-- The same off-route alternatives as SearchRun. Keep the contact
classification tied to the actual 4-2 projection in the direct case. -/
def ClassifiedWith (search : Nat → Nat → (Nat → Int) → Prop)
    (rom : Selector.ROM) (step : Nat → Nat → Nat → Prop)
    (ws es : List Nat) (axe : Nat) :=
  Log step 1 ws es ∧
  (ws ≠ target → Charge ws axe ∨ Aggregate.Walk ws axe 4587) ∧
  (ws = target → Intervals CastleRoute axe ∨
    ∃ (d : Direct axe), ∃ count x s, Covered d ∧ Wall.Tunnel d.runOne ∧
      CastleRoute d.last ∧ search d.runFour count x ∧ Drop.Opening x s ∧
      Classified rom d x count)

abbrev ClassifiedRun := ClassifiedWith FourTwo.Search

/-- Allow arbitrary contact lengths. Supply local movement bounds
for the first sixteen moves after each impact instead of the
aggregate distance premise in FourTwo.Search. -/
def MotionSearch (ticks count : Nat) (x : Nat → Int) :=
  ∃ a b y v t, FreezeSearch.RoomWith x (FreezeSearch.MotionPrefix x) a count ∧
    Roof.Path y v t b ∧ a+b ≤ ticks

abbrev MotionRun := ClassifiedWith MotionSearch

variable {step : Nat → Nat → Nat → Prop}

theorem MotionRun.project (run : MotionRun rom step ws es axe) :
    ClassifiedRun rom step ws es axe := by
  refine ⟨run.1,run.2.1,fun direct ↦ ?_⟩
  rcases run.2.2 direct with intervals | ⟨d,count,x,s,c,t,j,p,o,h⟩
  · exact .inl intervals
  obtain ⟨n,b,y,v,u,room,exit,time⟩ := p
  by_cases short : n ≤ 576
  · exact .inr ⟨d,count,x,s,c,t,j,⟨n,b,y,v,u,room.projectMotion o short,exit,time⟩,o,h⟩
  have := Roof.lower exit
  have := direct_bound d c t (FourTwo.attainable (by omega)) j
  obtain ⟨e,m,l,ledger,journey,total⟩ := intervals_optimal.1
  exact .inl ⟨e,m,l,ledger,journey,by omega⟩

theorem ClassifiedRun.search (run : ClassifiedRun rom step ws es axe) :
    SearchRun step ws es axe := by
  refine ⟨run.1,run.2.1,fun direct ↦ ?_⟩
  rcases run.2.2 direct with intervals | ⟨d,count,x,s,c,t,j,p,o,_⟩
  · exact .inl intervals
  exact .inr ⟨d,count,x,s,c,t,j,p,o⟩

theorem classifiedMinimum (ok : Sound step)
    (code : PairCode rom) (side : TopCode rom) (floor : BandCode rom)
    (brick : LowerHeadCode rom) (clear : TopGeometry rom)
    (gate : FootGate rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (gravity : PlayerGravity rom) (coin : CoinGate rom)
    (run : ClassifiedRun rom step ws es axe) :
    17865 ≤ axe ∧ (axe = 17865 → ws = target ∧
      ∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) := by
  refine ⟨?_,fun tie ↦ order ok run.search (by omega)⟩
  apply Nat.le_of_not_gt
  intro fast
  rcases run.2.2 (order ok run.search (by omega)).1 with intervals | ⟨d,count,x,s,c,t,j,p,o,h⟩
  · exact (Nat.not_le_of_gt fast) (intervals_optimal.2 _ intervals)
  obtain ⟨rfl,_,a,b,n,start,finish,time,room,camera,candidate,budget,i,u,_,f⟩ :=
    fasterUncovered code side floor brick clear d c t j p o fast
  have clock := clocks d c t j p o fast
  have blocked : ¬ ClearRise rom x a b := fun air ↦
    air.excluded code.movement code.jump gate code.wall loop column room.start o candidate
  rcases h clock rfl a b n start finish time room camera candidate budget with
    arc | air | rise | jump | spans | pushes | cross | foot | rapid | reset | hit | second | pair | descent | pipe | protectedTrace
  · exact blocked (arc.clear code.jump gravity gate coin)
  · exact blocked air
  · exact rise.excluded code.movement room.start o candidate
  · exact jump.excluded code.movement floor room.start o candidate
  · have := (earlierCard d c t j p o fast).2.2.1
    exact spans.excluded code side floor loop column gate room (by omega) candidate o finish budget camera
  · have := (earlierCard d c t j p o fast).2.2.1
    exact pushes.excluded code side room (by omega) candidate o
  · exact cross.excluded code side floor candidate o
  · have := (earlierCard d c t j p o fast).2.2.1
    exact foot.excluded code room (by omega) candidate o
  · have := (earlierCard d c t j p o fast).2.2.1
    exact rapid.excluded code loop column gate gravity room (by omega) candidate o
  · have := (earlierCard d c t j p o fast).2.2.1
    exact reset.excluded code side loop column gate gravity room (by omega) finish candidate o budget camera
  · exact i hit
  · exact u second
  · have := (earlierCard d c t j p o fast).2.2.1
    exact pair.excluded code side brick loop column gate gravity room (by omega)
      finish candidate o budget
  · have := (earlierCard d c t j p o fast).2.2.1
    exact descent.excluded code side floor brick loop column gate gravity clear room (by omega)
      finish candidate o budget
  · have := (earlierCard d c t j p o fast).2.2.1
    exact pipe.excluded code room (by omega) finish candidate o budget camera
  · exact f protectedTrace

theorem motionMinimum (ok : Sound step)
    (code : PairCode rom) (side : TopCode rom) (floor : BandCode rom)
    (brick : LowerHeadCode rom) (clear : TopGeometry rom)
    (gate : FootGate rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (gravity : PlayerGravity rom) (coin : CoinGate rom)
    (run : MotionRun rom step ws es axe) :
    17865 ≤ axe ∧ (axe = 17865 → ws = target ∧
      ∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) :=
  classifiedMinimum ok code side floor brick clear gate loop column gravity coin run.project

theorem classifiedAttainable (rom : Selector.ROM) (one : step 1 4 2816) (four : step 4 8 768) :
    ClassifiedRun rom step target [2816,768] 17865 := by
  have ref := accepts one four
  exact ⟨ref.1,ref.2.1,fun h ↦ .inl (ref.2.2 h)⟩

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.classifiedMinimum
#print axioms Speedrun.Warps.WorldStore.classifiedAttainable
#print axioms Speedrun.Warps.WorldStore.motionMinimum
