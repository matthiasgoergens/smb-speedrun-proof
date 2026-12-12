import Speedrun.LegClock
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

/-- Time from frame 3 onwards with optional uncharged waits.
This projection has no Direct record or additional surface test. -/
def Intervals (castle : Nat → Prop) (axe : Nat) :=
  ∃ e m last, DrawClock.Ledger e m ∧ castle last ∧ 3 + e + m + last ≤ axe

/-- NTSC power-on to axe contact. Use either a shared Direct record
or the interval accounting. Other orders only pay coarse costs. -/
def ModelWith (castle : Nat → Prop) (ws : List Nat) (axe : Nat) :=
  (Trip 1 ws axe ∨ Path Early 1 ws axe ∨
    Aggregate.Route ws axe (Aggregate.allowance ws) ∨ Aggregate.Walk ws axe 4587 ∨
    Path WorldThree.Charge 1 ws axe) ∧
  (ws = target → (∃ d : Direct axe, Covered d ∧ Wall.Tunnel d.runOne ∧
    FourTwo.Rooms d.runFour ∧ castle d.last) ∨ Intervals castle axe)

abbrev Model := ModelWith CastleRoute

theorem ModelWith.project (h : ModelWith castle ws axe)
    (convert : ∀ n, castle n → other n) : ModelWith other ws axe := by
  refine ⟨h.1,fun order => ?_⟩
  rcases h.2 order with ⟨d,c,t,r,last⟩ | ⟨e,m,n,legs,last,time⟩
  · exact .inl ⟨d,c,t,r,convert _ last⟩
  exact .inr ⟨e,m,n,legs,convert _ last,time⟩

theorem accepts : Model target 17865 :=
  ⟨.inl Warps.reference,fun _ =>
    .inl ⟨referenceSplits,covered_reference,.inl Wall.reference,
      FourTwo.attainable (by decide),castle_ref.route⟩⟩

theorem tied_intervals (legs : DrawClock.Timed xs DrawClock.course)
    (j : CastlePath.Journey .start last rooms)
    (time : 3 + (DrawClock.sum xs).ticks + (DrawClock.sum xs).missed + last ≤ 17865) :
    xs = DrawClock.course.map DrawClock.Interval.price ∧
    last = 2644 ∧ rooms = CastlePath.itinerary .start := by
  have castle : 2644 ≤ last := CastlePath.lower j
  have total : DrawClock.sum (DrawClock.course.map DrawClock.Interval.price) =
      ⟨15203,15⟩ := rfl
  rcases DrawClock.audit legs with eq | late
  · rw [eq,total] at time
    change 15221 + last ≤ 17865 at time
    exact ⟨eq,by omega,CastlePath.forced j (by change last ≤ 2644; omega)⟩
  rw [total] at late
  change 15218 < _ at late
  omega

theorem intervals_optimal : Intervals CastleRoute 17865 ∧
    ∀ axe, Intervals CastleRoute axe → 17865 ≤ axe := by
  refine ⟨⟨_,_,_,DrawClock.witness,castle_ref.route,by decide⟩,?_⟩
  rintro axe ⟨e,m,n,legs,⟨rooms,j⟩,time⟩
  have := DrawClock.budget legs
  have castle : 2644 ≤ n := CastlePath.lower j
  omega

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
  · refine ⟨?_,fun _ => order⟩
    rcases projection order with ⟨d,covered,tunnel,rooms,castle⟩ | legs
    · exact direct_bound d covered tunnel rooms castle
    exact intervals_optimal.2 _ legs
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
#print axioms Speedrun.Warps.AnyPercent.tied_intervals
#print axioms Speedrun.Warps.AnyPercent.intervals_optimal
#print axioms Speedrun.Warps.AnyPercent.castle_order
#print axioms Speedrun.Warps.AnyPercent.castle_lower
#print axioms Speedrun.Warps.AnyPercent.optimal
