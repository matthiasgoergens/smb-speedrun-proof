import Speedrun.ResetSpan
import Speedrun.WallDescent
import Speedrun.WallTravel
import Speedrun.SearchRun
import Speedrun.NearCastle

namespace Speedrun.Warps.WorldStore
open AnyPercent World11 Skid

/-- Unique enabled transition for this segment, allowing slack
after the required masked loads. -/
def Takes (phase lag load elapsed tick : Nat) :=
  Card phase lag load elapsed ∧
  ∀ t : Nat, (t+1)%21 = phase → load+154 ≤ t+lag → t+lag ≤ elapsed → t = tick

structure FastClocks (d : Direct axe) : Prop where
  one : Takes 19 3 (542+d.runOne+48) d.warpOne 2034
  four : Takes 19 4 (542+d.runFour+48+27+48) d.warpFour 1866
  eight : ∀ load, SmallCastle 6000 5700 301 load →
    Card 1 1 load d.eight → Takes 1 1 load d.eight 3045
  bullet : ∀ load, Bullet.End d.grabTwo d.doorTwo load →
    Card 1 1 load d.two → Takes 1 1 load d.two 2142
  hammer : ∀ load, Hammer.End d.grabThree d.doorThree →
    Finish 301 d.grabThree d.doorThree load → Card 1 1 load d.three →
    Takes 1 1 load d.three 2100
  last : d.last ≤ 2664
  castle : ∀ rooms, CastlePath.Journey .start d.last rooms →
    CastlePath.Options .start rooms d.last
  slack : (d.first-1942) + (d.warpOne-2037) + (d.four-2061) + (d.warpFour-1870) +
    (d.eight-3046) + (d.two-2143) + (d.three-2101) + (d.last-2644) ≤ axe-17844

theorem clocks (d : Direct axe) (covered : Covered d) (tunnel : Wall.Tunnel d.runOne)
    (castle : CastleRoute d.last) (search : FourTwo.Search d.runFour 1 x)
    (opening : Drop.Opening x s) (fast : axe < 17865) : FastClocks d := by
  obtain ⟨_,_,_,warp,_,bus⟩ := earlierCard d covered tunnel castle search opening fast
  have first := normal_optimal.2 _ d.opening
  have one := Wall.split tunnel d.toFour
  have four := four_one d.firstCastle
  obtain ⟨a,route,cardA⟩ := d.secondCastle
  obtain ⟨b,enemy,cardB⟩ := covered
  obtain ⟨c,pole,finish,cardC⟩ := d.hammer
  have stage := eight_one route
  have endB := Bullet.lower enemy
  have endC := Hammer.no_improvement pole finish
  have eight : 3046 ≤ d.eight := by obtain ⟨_,_,_,_⟩ := cardA; omega
  have two : 2143 ≤ d.two := by obtain ⟨_,_,_,_⟩ := cardB; omega
  have three : 2101 ≤ d.three := by obtain ⟨_,_,_,_⟩ := cardC; omega
  obtain ⟨_,journey⟩ := castle
  have last : 2644 ≤ d.last := CastlePath.lower journey
  have time := d.elapsed
  refine ⟨⟨d.toFour,?_⟩,⟨d.toEight,bus⟩,?_,?_,?_,by omega,?_,by omega⟩
  · intro t grid lo hi
    have := Wall.split (elapsed := t+3) tunnel ⟨t,grid,lo,by omega⟩
    omega
  · intro load level card
    have := eight_one level
    exact ⟨card,fun t grid lo hi ↦ by omega⟩
  · intro load level card
    have := Bullet.lower level
    exact ⟨card,fun t grid lo hi ↦ by omega⟩
  · intro load level endStage card
    have := Hammer.no_improvement level endStage
    exact ⟨card,fun t grid lo hi ↦ by omega⟩
  · intro rooms h
    exact CastlePath.near h (by decide) (by change d.last < 2644+42; omega)

variable {step : Nat → Nat → Nat → Prop}

/-- All constraints hold together on one world-store history and
one set of projected splits. -/
theorem globalClocks (ok : Sound step) (run : SearchRun step ws es axe)
    (fast : axe < 17865) :
    ws = target ∧ (∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) ∧
    17844 ≤ axe ∧ ∃ (d : Direct axe), ∃ x s, Covered d ∧ Wall.Tunnel d.runOne ∧
      CastleRoute d.last ∧ FourTwo.Search d.runFour 1 x ∧ Drop.Opening x s ∧
      FastClocks d ∧ 1047 ≤ d.runFour ∧ d.runFour ≤ 1051 ∧
      1870 ≤ d.warpFour ∧ d.warpFour < 1891 := by
  obtain ⟨route,edges⟩ := order ok run (by omega)
  obtain ⟨d,x,s,c,t,j,p,o,low,rest⟩ := searchOfFaster ok run fast
  exact ⟨route,edges,low,d,x,s,c,t,j,p,o,clocks d c t j p o fast,rest⟩

/-- The local coverage obligation left by the global proof.
For a given contact the approach restriction is needed only before
pixel 468. The approach may be omitted if another certificate applies. -/
def Outstanding (rom : Selector.ROM) (x : Nat → Int) (a b n : Nat) :=
  let extra := x n / 256 - 1348
  let k := (b : Int)-a-1
  ¬ ArcCoverage rom x a b ∧ ¬ ClearRise rom x a b ∧ ¬ RiseCoverage rom x a b ∧
  ¬ JumpCoverage rom x a b ∧
  ¬ ResetCoverage rom x a b n ∧ ¬ ShortPush rom x a b ∧ ¬ EntryCrossing rom x a b ∧ ¬ FootExclusion rom x a b ∧
  ¬ RapidCoverage rom x a b ∧ ¬ RapidReset rom x a b n ∧
  ¬ Interrupted rom x a b ∧ ¬ SecondCoverage rom x a b ∧
  ¬ PairCoverage rom x a b ∧ ¬ PairTrace rom x a b n ∧
  ¬ WallDescent rom x a b n ∧ ¬ FreezeSearch.Protected x b ∧
  (Approach rom x a → DriftEvidence rom x a b →
    (a ≤ 199 → 10+extra ≤ k ∧ 574+extra ≤ n) ∧
    (x (a+1) < 468*256 → 9+extra ≤ k ∧ 573+extra ≤ n) ∧
    (x (a+1) < 467*256+64 → 10+extra ≤ k ∧ 574+extra ≤ n) ∧
    (x (a+1) < 466*256+48 → 11+extra ≤ k ∧ 575+extra ≤ n))

/-- A faster global run cannot supply a forward parser trace for
every relevant side call of an uninterrupted rising arc. -/
theorem Outstanding.noFieldArc (gap : Outstanding rom x a b n) :
    ¬ ArcUsing (Skid.Draw.Observation rom) rom x a b :=
  fun arc => gap.1 (Skid.Draw.observedArc arc)

theorem Outstanding.noTimedArc (gap : Outstanding rom x a b n)
    (room : FreezeSearch.Room x n 1) (candidate : FourTwo.Contender x a b) :
    ¬ ArcUsing (Skid.Draw.Timed rom x b) rom x a b :=
  fun arc => gap.1 (Skid.Draw.timedArc room candidate arc)

#print axioms Outstanding.noTimedArc
#print axioms Outstanding.noFieldArc

theorem globalContact (ok : Sound step) (run : SearchRun step ws es axe)
    (fast : axe < 17865) (code : PairCode rom) (side : TopCode rom)
    (floor : BandCode rom) (brick : LowerHeadCode rom) (clear : TopGeometry rom)
    (feet : ClearFeet rom) (gate : FootGate rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gravity : PlayerGravity rom) (coin : CoinGate rom) :
    ws = target ∧ (∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) ∧
    17844 ≤ axe ∧ ∃ (d : Direct axe), ∃ x s a b n,
      Covered d ∧ Wall.Tunnel d.runOne ∧ CastleRoute d.last ∧
      FastClocks d ∧ 1047 ≤ d.runFour ∧ d.runFour ≤ 1051 ∧
      FourTwo.Search d.runFour 1 x ∧ Drop.Opening x s ∧
      50 ≤ a ∧ b+21 ≤ n-6 ∧ n+475 ≤ d.runFour ∧ FreezeSearch.Room x n 1 ∧
      x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 ∧
      FourTwo.Contender x a b ∧ PipeBudget x a b n ∧
      PipeDeadline rom x a b n ∧ PipeScroll.Deadline x a b n ∧
      PipeScroll.ContenderLimits rom x a b n d.runFour ∧
      ¬ PipeScroll.Coverage rom x a b n ∧ Outstanding rom x a b n := by
  obtain ⟨route,edges,low,d,x,s,c,t,j,p,o,clock,lo,hi,_⟩ := globalClocks ok run fast
  obtain ⟨_,_,a,b,n,start,finish,time,room,camera,candidate,budget,i,u,v,f⟩ :=
    fasterUncovered code side floor brick clear d c t j p o fast
  have blocked : ¬ ClearRise rom x a b := fun h ↦
    h.excluded code.movement code.jump gate code.wall loop column room.start o candidate
  refine ⟨route,edges,low,d,x,s,a,b,n,c,t,j,clock,lo,hi,p,o,start,finish,time,room,camera,
    candidate,budget,pipeDeadline rom room (by omega) finish candidate o budget,
    PipeScroll.deadline room (by omega) finish candidate o budget,
    PipeScroll.contenderLimits code.movement room time hi finish candidate o budget camera,
    fun h ↦ h.excluded code room (by omega) finish candidate o budget camera,
    fun arc ↦ blocked (arc.clear code.jump gravity gate coin),blocked,
    fun rise ↦ rise.excluded code.movement room.start o candidate,
    fun jump ↦ jump.excluded code.movement floor room.start o candidate,
    fun resets ↦ resets.excluded code side floor loop column gate room (by omega) candidate o finish budget camera,
    fun pushes => pushes.excluded code side room (by omega) candidate o,
    fun cross ↦ cross.excluded code side floor candidate o,
    fun foot ↦ foot.excluded code room (by omega) candidate o,
    fun rapid ↦ rapid.excluded code loop column gate gravity room (by omega) candidate o,
    fun reset ↦ reset.excluded code side loop column gate gravity room (by omega) finish candidate o budget camera,
    i,u,v,fun pair ↦ pair.excluded code side brick loop column gate gravity room (by omega)
      finish candidate o budget,
    fun descent ↦ descent.excluded code side floor brick loop column gate gravity clear room
      (by omega) finish candidate o budget,f,?_⟩
  intro entry evidence
  have drift := evidence.limit code.movement code.wall candidate o
  exact ⟨entry.early code.movement code.wall feet drift room candidate o budget camera,
    entry.deadlines code.movement code.wall feet drift room candidate budget camera⟩

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.globalClocks
#print axioms Speedrun.Warps.WorldStore.globalContact
#print axioms Speedrun.Warps.WorldStore.clocks
