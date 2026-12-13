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

/-- Test geometry only on advancing marked resets. The foot probe
precedes the one-pixel push, so use the column just left of the exit. -/
def PushGeometry (rom : ROM) (x : Nat → Int) (a : Nat) (frames : Nat → CPU) :=
  ∀ i < 6, let j := a+1+i
    x j < 468*256 → x j < x (j+1) → Release rom (frames (j+1)) →
    (∃ t y, FootBand y ∧ touches rom t ((x (j+1)/256-1).toNat) y = true) ∨
      ForwardSide rom (x (j+1))

theorem Segment.approach (code : Code rom) (transit : Transit.Code rom)
    (drift : DriftCode rom) (feet : ClearFeet rom)
    (seg : Segment rom x a b k frames)
    (bounds : ∀ i, a ≤ i → i ≤ b+k → 128*256 ≤ x i ∧ x i < 16777216-256)
    (near : 466*256 ≤ x (a+1)) (candidate : FourTwo.Contender x a b)
    (budget : PipeBudget x a b n) (pipe : 1348*256 ≤ x n) (early : n ≤ 576)
    (geo : PushGeometry rom x a frames) : Skid.Approach rom x a := by
  obtain ⟨_,slow,ready,steps⟩ := seg.driftData code transit drift.pair bounds
  have duration := candidate.1.2.2.1
  refine ⟨fun i ↦ speeds frames (a+1+i), slow, ?_⟩
  intro i hi before
  let j := a+1+i
  have lo : a+1 ≤ j := by omega
  have lt : j < b := by omega
  have step := steps j lo lt
  dsimp only
  refine .inr (.inr ⟨⟨_,_,step⟩,?_⟩)
  intro reset
  apply Int.le_of_not_gt
  intro advance
  obtain ⟨left,right⟩ := resetRange near steps candidate budget pipe early lo lt before advance reset
  have low := (steps.speed (Nat.le_refl _) slow (by omega : a+1+i ≤ b) (by omega)).1
  unfold BurstSteps.ceiling at low
  have start := seg.position j (by omega) (by omega)
  have stop := seg.position (j+1) (by omega) (by omega)
  have release := (seg.drift j lo lt).forwardReset code transit drift.pair (ready j lo (by omega))
    (by rw [start]; have := bounds j (by omega) (by omega); omega)
    (by rw [stop]; omega)
    (show speeds frames (a+1+i) ≤ 3895 by omega) reset (by rw [start,stop]; exact advance)
  rcases geo i hi before advance release with ⟨t,y,band,touch⟩ | side
  · have cap := steps.early (Nat.le_refl _) slow lt (k := i) (by omega)
    have lower : 463*256 ≤ x (a+1+i+1) := left
    rw [feet t _ y (by omega) (by omega) band] at touch
    contradiction
  exact side.excluded drift left right

#print axioms Segment.approach
end Speedrun.Warps.Skid.PadMotion
