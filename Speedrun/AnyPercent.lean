import Speedrun.FourTwo
import Speedrun.Wall
import Speedrun.CastlePath
import Speedrun.WorldThree

namespace Speedrun.Warps.AnyPercent
open CastleRuns

/-- Time from first control in 8-4 to axe contact. Require three
down pipes, one side pipe and the four pipe rises. Extra elapsed
time, including waits for a particular enemy phase, is free to vary. -/
def Castle (ticks : Nat) :=
  ∃ a b c d e, Loop a ∧ Clip b ∧ CastleRuns.Turn c ∧ Swim.Room d ∧ Axe e ∧
    a+b+c+d+e+3*(48+122)+(52+122) ≤ ticks

theorem castle_lower (h : Castle ticks) : 2644 ≤ ticks := by
  obtain ⟨_,_,_,_,_,loop,clip,turn,swim,axe,time⟩ := h
  have := loop_lower loop
  have := clip_lower clip
  have := turn_lower turn
  have := Swim.lower swim
  have := axe_lower axe
  omega

theorem castle_ref : Castle 2644 :=
  ⟨524,267,195,696,278,loop_ref,clip_ref,turn_ref,Swim.optimal.1,axe_ref,by decide⟩

def CastleRoute (ticks : Nat) :=
  ∃ rooms, CastlePath.Journey .start ticks rooms

theorem Castle.route (h : Castle ticks) : CastleRoute ticks := by
  obtain ⟨_,_,_,_,_,l,c,t,w,z,time⟩ := h
  exact ⟨_,CastlePath.direct l c t w z time⟩

/-- NTSC power-on to axe contact. The same split record must
support all projections. Other world orders only pay coarse costs. -/
def ModelWith (castle : Nat → Prop) (ws : List Nat) (axe : Nat) :=
  (Trip 1 ws axe ∨ Path Early 1 ws axe ∨
    Aggregate.Route ws axe (Aggregate.allowance ws) ∨ Aggregate.Walk ws axe 4587 ∨
    Path WorldThree.Charge 1 ws axe) ∧
  (ws = target → ∃ d : Direct axe, Covered d ∧ Wall.Tunnel d.runOne ∧
    FourTwo.Rooms d.runFour ∧ castle d.last)

abbrev Model := ModelWith CastleRoute

theorem ModelWith.project (h : ModelWith castle ws axe)
    (convert : ∀ n, castle n → other n) : ModelWith other ws axe := by
  refine ⟨h.1,fun order => ?_⟩
  obtain ⟨d,c,t,r,last⟩ := h.2 order
  exact ⟨d,c,t,r,convert _ last⟩

theorem accepts : Model target 17865 :=
  ⟨.inl Warps.reference,fun _ =>
    ⟨referenceSplits,covered_reference,.inl Wall.reference,
      FourTwo.attainable (by decide),castle_ref.route⟩⟩

theorem direct_bound (d : Direct axe) (covered : Covered d)
    (tunnel : Wall.Tunnel d.runOne) (rooms : FourTwo.Rooms d.runFour)
    (castle : CastleRoute d.last) : 17865 ≤ axe := by
  have := remaining_budget covered
  have := Wall.split tunnel d.toFour
  have := FourTwo.split rooms d.toEight
  obtain ⟨_,j⟩ := castle
  have : 2644 ≤ d.last := CastlePath.lower j
  omega

/-- Even allowing delays in earlier stages, an axe tie requires
the five-room sequence. The route may include arbitrary pipe trips. -/
theorem castle_order (d : Direct axe) (covered : Covered d)
    (tunnel : Wall.Tunnel d.runOne) (rooms : FourTwo.Rooms d.runFour)
    (j : CastlePath.Journey .start d.last path) (fast : axe ≤ 17865) :
    path = CastlePath.itinerary .start := by
  have := remaining_budget covered
  have := Wall.split tunnel d.toFour
  have := FourTwo.split rooms d.toEight
  apply CastlePath.forced j
  change d.last ≤ 2644
  omega

theorem minimum (model : Model ws axe) : 17865 ≤ axe ∧ (axe = 17865 → ws = target) := by
  obtain ⟨graph,projection⟩ := model
  by_cases order : ws = target
  · obtain ⟨d,covered,tunnel,rooms,castle⟩ := projection order
    exact ⟨direct_bound d covered tunnel rooms castle,fun _ => order⟩
  · rcases graph with run | run | run | run | run
    · have := detour run order
      omega
    · have := before_castle run order
      omega
    · have := Aggregate.adaptive run order
      omega
    · have := Aggregate.walk_lower run
      omega
    · have := WorldThree.detour run order
      omega

/-- Global time optimality in the projected model. This theorem
does not assert that every cartridge execution projects into Model. -/
theorem optimal : Model target 17865 ∧
    ∀ ws axe, Model ws axe → 17865 ≤ axe ∧ (axe = 17865 → ws = target) :=
  ⟨accepts,fun _ _ => minimum⟩

end Speedrun.Warps.AnyPercent
#print axioms Speedrun.Warps.AnyPercent.castle_order
#print axioms Speedrun.Warps.AnyPercent.castle_lower
#print axioms Speedrun.Warps.AnyPercent.optimal
