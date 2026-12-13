import Speedrun.DriftReplay

namespace Speedrun.Warps.Skid.PadMotion
open Selector Selector.Background NES WorldStore

/-- At low incoming speed the unaided move cannot pay for a
backwards wall correction and still make net forward progress. -/
theorem Tick.forwardReset (code : Code rom) (transit : Transit.Code rom) (pair : PairCode rom)
    (tick : Tick rom s t predicate) (input : Prepared rom s)
    (left : 640 ≤ coord s.ram) (right : coord t.ram < 16777216-256)
    (low : (velocity s.ram).units ≤ 3895) (slow : (velocity t.ram).units ≤ 255)
    (advance : coord s.ram < coord t.ram) : Release rom t := by
  obtain ⟨_,m,n,es,raw,collision,_,tail⟩ := tick.preCollision transit pair
  obtain ⟨out,gain,dist,_⟩ :=
    (raw.update pair.movement input.1).travel code pair.movement left input.2
  by_cases marked : ReachesWall es ∧ PushMark n
  · have range := out.1
    unfold Velocity.units at range
    exact ⟨m,n,es,collision,marked.1,marked.2,by omega,tail.pos,congrArg Velocity.units tail.speed⟩
  have contact := (collision.released pair (fun h p ↦ marked ⟨h,p⟩)).1
  rw [tail.pos,tail.speed] at contact
  have := contact.result pair.wall right
  omega

/-- Replaying a slow exit also bounds the remaining travel from it,
even if the following drift contains further wall corrections. -/
theorem resetRange {x v : Nat → Int} (near : 466*256 ≤ x (a+1))
    (steps : BurstSteps x v f (a+1) b) (candidate : FourTwo.Contender x a b)
    (budget : PipeBudget x a b n) (pipe : 1348*256 ≤ x n) (early : n ≤ 576)
    (lo : a+1 ≤ j) (hi : j < b) (before : x j < 468*256)
    (advance : x j < x (j+1)) (slow : v (j+1) ≤ 255) :
    463*256 ≤ x (j+1) ∧ x (j+1) < 479*256 := by
  have cap := candidate.2.2.2 j hi
  obtain ⟨_,limit,_,_,gain,_⟩ := candidate.1
  unfold PipeBudget slip at budget
  dsimp only at budget
  have rest : BurstSteps x v f (j+1) b := fun i l h ↦ steps i (by omega) h
  have avg := rest.average slow (by omega : j+1+(b-(j+1)) ≤ b) (by omega)
  rw [show j+1+(b-(j+1)) = b by omega] at avg
  by_cases eq : j = a+1
  · subst j
    omega
  by_cases short : b-a-1 ≤ 12 <;> omega

#print axioms Tick.forwardReset
#print axioms resetRange
end Speedrun.Warps.Skid.PadMotion
