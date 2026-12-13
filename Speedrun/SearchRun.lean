import Speedrun.WorldStore
import Speedrun.OpenFourExample

namespace Speedrun.Warps.WorldStore
open AnyPercent Skid

variable {step : Nat → Nat → Nat → Prop}

/-- A world-store history with the original off-route prices.
On the direct route accept the interval clock or a 4-2 search.
The search does not assume any classification of the contacts. -/
def SearchRun (step : Nat → Nat → Nat → Prop) (ws es : List Nat) (axe : Nat) :=
  Log step 1 ws es ∧
  (ws ≠ target → Charge ws axe ∨ Aggregate.Walk ws axe 4587) ∧
  (ws = target → Intervals CastleRoute axe ∨
    ∃ (d : Direct axe), ∃ count x s, Covered d ∧ Wall.Tunnel d.runOne ∧
      CastleRoute d.last ∧ FourTwo.Search d.runFour count x ∧ Drop.Opening x s)

theorem relax (run : Model step ws es axe) : SearchRun step ws es axe :=
  ⟨run.1,run.2.1,fun order ↦ .inl (run.2.2 order)⟩

/-- Even the relaxed minimum must use two warps at these scroll
positions. No warp, warp destination or warp order is supplied. -/
theorem order (ok : Sound step) (run : SearchRun step ws es axe) (fast : axe ≤ 17865) :
    ws = target ∧ ∃ a b, es = [a,b] ∧ 2816 ≤ a ∧ 768 ≤ b := by
  obtain ⟨log,detour,_⟩ := run
  have route : ws = target := by
    apply Classical.byContradiction
    intro other
    have path : Model step ws es axe :=
      ⟨log,detour,fun h ↦ (other h).elim⟩
    obtain ⟨lower,tie⟩ := minimum ok path
    exact other (tie (by omega)).1
  subst ws
  exact ⟨rfl,log.targetEdges ok⟩

/-- Recover the qualifying direct run with its actual clock. -/
theorem searchOfFaster (ok : Sound step) (run : SearchRun step ws es axe)
    (fast : axe < 17865) :
    ∃ (d : Direct axe), ∃ x s, Covered d ∧ Wall.Tunnel d.runOne ∧
      CastleRoute d.last ∧ FourTwo.Search d.runFour 1 x ∧ Drop.Opening x s ∧
      17844 ≤ axe ∧ 1047 ≤ d.runFour ∧ d.runFour ≤ 1051 ∧
      1870 ≤ d.warpFour ∧ d.warpFour < 1891 := by
  rcases run.2.2 (order ok run (by omega)).1 with legs | ⟨d,count,x,s,c,t,j,p,o⟩
  · exact (Nat.not_le_of_gt fast (intervals_optimal.2 _ legs)).elim
  obtain ⟨low,start,finish,first,last,_⟩ := earlierCard d c t j p o fast
  obtain ⟨rfl,_⟩ := FourTwo.contender p d.toEight last
  exact ⟨d,x,s,c,t,j,p,o,low,start,finish,first,last⟩

theorem searchTight (ok : Sound step) (one : step 1 4 2816) (four : step 4 8 768) :
    SearchRun step target [2816,768] 17844 ∧
    ∀ ws es axe, SearchRun step ws es axe → 17844 ≤ axe := by
  constructor
  · exact ⟨.via one (.via four .axe),fun h ↦ (h rfl).elim,fun _ ↦
      .inr ⟨OpenFourExample.direct,1,_,_,covered_reference,.inl Wall.reference,
        castle_ref.route,OpenFourExample.search,OpenFourExample.opening⟩⟩
  intro ws es axe run
  by_cases fast : axe < 17865
  · obtain ⟨_,_,_,_,_,_,_,_,low,_⟩ := searchOfFaster ok run fast
    exact low
  omega

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.order
#print axioms Speedrun.Warps.WorldStore.searchOfFaster
#print axioms Speedrun.Warps.WorldStore.searchTight
