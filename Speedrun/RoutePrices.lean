import Speedrun.GlobalClocks

namespace Speedrun.Warps.WorldStore
open CastlePath CastlePath.Room AnyPercent

variable {step : Nat → Nat → Nat → Prop}

/-- Retain the chosen 8-4 rooms in a direct search projection. -/
def Via (step : Nat → Nat → Nat → Prop) (rooms : List Room) (axe : Nat) :=
  ∃ es, Log step 1 target es ∧ ∃ (d : Direct axe), ∃ x s,
    Covered d ∧ Wall.Tunnel d.runOne ∧ Journey start d.last rooms ∧
    FourTwo.Search d.runFour 1 x ∧ Drop.Opening x s

theorem Via.run (via : Via step rooms axe) : ∃ es, SearchRun step target es axe := by
  obtain ⟨es,log,d,x,s,c,t,j,p,o⟩ := via
  exact ⟨es,log,fun h ↦ (h rfl).elim,fun _ ↦ .inr ⟨d,1,x,s,c,t,⟨_,j⟩,p,o⟩⟩

theorem via_of_faster (ok : Sound step) (run : SearchRun step ws es axe)
    (fast : axe < 17865) : ws = target ∧ ∃ rooms, Via step rooms axe := by
  obtain ⟨rfl,_⟩ := WorldStore.order ok run (by omega)
  obtain ⟨d,x,s,c,t,⟨rooms,j⟩,p,o,_⟩ := searchOfFaster ok run fast
  exact ⟨rfl,rooms,es,run.1,d,x,s,c,t,j,p,o⟩

def Prices (rooms : List Room) (axe : Nat) :=
  (rooms = [start,raised,turn,pool,final] ∧ 17844 ≤ axe) ∨
  (rooms = [start,pool,final] ∧ 17845 ≤ axe) ∨
  (rooms = [start,turn,pool,final] ∧ 17847 ≤ axe) ∨
  (rooms = [start,raised,pool,final] ∧ 17847 ≤ axe)

theorem Via.price (via : Via step rooms axe) (fast : axe < 17865) :
    Prices rooms axe := by
  obtain ⟨_,_,d,x,s,c,t,j,p,o⟩ := via
  have clock := clocks d c t ⟨_,j⟩ p o fast
  have options := clock.castle rooms j
  have cost := clock.slack
  have low : 2644 ≤ d.last := lower j
  have := (earlierCard d c t ⟨_,j⟩ p o fast).1
  simp [Options,itinerary] at options
  unfold Prices
  grind

theorem viaExample (one : step 1 4 2816) (four : step 4 8 768)
    (path : Journey start last rooms) : Via step rooms (15200+last) :=
  ⟨_,.via one (.via four .axe),OpenFourExample.ending last,_,_,
    covered_reference,.inl Wall.reference,path,OpenFourExample.search,OpenFourExample.opening⟩

/-- Each price can actually be met by the relaxed projection. -/
theorem sharp (one : step 1 4 2816) (four : step 4 8 768) :
    Via step [start,raised,turn,pool,final] 17844 ∧
    Via step [start,pool,final] 17845 ∧ Via step [start,turn,pool,final] 17847 ∧
    Via step [start,raised,pool,final] 17847 := by
  obtain ⟨rooms,j⟩ := castle_ref.route
  have eq := CastlePath.forced j (by decide)
  subst rooms
  exact ⟨viaExample one four j,viaExample one four shortcut,
    viaExample one four skipRaised,viaExample one four skipTurn⟩

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.via_of_faster
#print axioms Speedrun.Warps.WorldStore.Via.price
#print axioms Speedrun.Warps.WorldStore.sharp
