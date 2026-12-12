import Speedrun.WholeRun
import Speedrun.Bullet

namespace Speedrun.Warps

/-- Refine the old time-only allowance for the fast 8-2 finish. -/
def Covered (d : Direct axe) :=
  ∃ load, Bullet.End d.grabTwo d.doorTwo load ∧ Card 1 1 load d.two

theorem covered_reference : Covered referenceSplits :=
  ⟨1977,Bullet.reference,2142,by decide,by decide,by decide⟩

theorem eight_two_split {d : Direct axe} (ok : Covered d) : 2143 ≤ d.two := by
  obtain ⟨load,level,_,grid,lo,hi⟩ := ok
  have := Bullet.lower level
  omega

theorem rejects_early : ¬ Covered earlyBullet := by
  intro ok
  have := eight_two_split ok
  exact (by decide : ¬ 2143 ≤ 2122) this

/-- Losing time on an earlier split can still be worthwhile.
Only the total cost of the three outstanding intervals matters. -/
theorem remaining_budget {d : Direct axe} (ok : Covered d) :
    11293 + d.warpOne + d.warpFour + d.last ≤ axe := by
  have := joint d
  have := eight_two_split ok
  omega

def Chance (d : Direct axe) :=
  (Surface 2832 d.runOne ∧ d.runOne ≤ 1272) ∨
  d.runFour ≤ 1051 ∨ d.last ≤ 2643

theorem candidates {d : Direct axe} (ok : Covered d) (early : axe < 17865) :
    Chance d ∧ d.warpOne + d.warpFour + d.last ≤ 6571 := by
  have budget := remaining_budget ok
  obtain ⟨_,gridA,loA,hiA⟩ := d.toFour
  obtain ⟨_,gridB,loB,hiB⟩ := d.toEight
  refine ⟨?_,by omega⟩
  by_cases short : d.runOne ≤ 1272
  · exact .inl ⟨no_bonus d.tunnel short,short⟩
  exact .inr (by omega)

/-- Either weak itinerary argument suffices. A stronger projection
is needed only for the surviving world order. -/
def Model (ws : List Nat) (axe : Nat) :=
  (Trip 1 ws axe ∨ Path Early 1 ws axe) ∧
  (ws = target → ∃ d : Direct axe, Covered d)

theorem reference_model : Model target 17865 :=
  ⟨.inl reference,fun _ => ⟨referenceSplits,covered_reference⟩⟩

theorem earlier (model : Model ws axe) (fast : axe < 17865) :
    ws = target ∧ ∃ d : Direct axe, Covered d ∧ Chance d ∧
      d.warpOne + d.warpFour + d.last ≤ 6571 := by
  have order := (shortlist model.1 (fun h => (model.2 h).nonempty) fast).1
  obtain ⟨d,ok⟩ := model.2 order
  exact ⟨order,d,ok,candidates ok fast⟩

end Speedrun.Warps
#print axioms Speedrun.Warps.reference_model
#print axioms Speedrun.Warps.rejects_early
#print axioms Speedrun.Warps.earlier
