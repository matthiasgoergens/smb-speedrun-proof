import Speedrun.Freeze
import Speedrun.Mouth
import Speedrun.Turn

namespace Speedrun.Warps.Ceiling
open CastleRuns

/-- Take the last maximum, including on paths with several reversals. -/
private theorem peak (x : Nat → Int) (n : Nat) :
    ∃ p ≤ n, ∀ i ≤ n, x i ≤ x p ∧ (x p = x i → i ≤ p) := by
  induction n with
  | zero =>
    refine ⟨0, by omega, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  | succ n ih =>
    obtain ⟨p,hp,h⟩ := ih
    by_cases last : x p ≤ x (n+1)
    · refine ⟨n+1,by omega,?_⟩
      intro i hi
      by_cases e : i = n+1
      · subst i
        simp
      have := h i (by omega)
      omega
    · refine ⟨p,by omega,?_⟩
      intro i hi
      by_cases e : i = n+1
      · subst i
        omega
      exact h i (by omega)

/-- From above the final stretch of roof to below it. Assume a solid
left foot probe prevents descent through the top row. -/
structure Crossing (x y : Nat → Int) (n : Nat) : Prop where
  above : y 0 ≤ 0
  below : 0 < y n
  support : ∀ i < n, y i ≤ 0 →
    (170 ≤ (x (i+1) / 256 + 3) / 16 ∧ (x (i+1) / 256 + 3) / 16 ≤ 186) → y (i+1) ≤ 0
  east : ∀ i ≤ n, 2720*256 ≤ x i

theorem edge (c : Crossing x y n) : ∃ i ≤ n, 2989*256 ≤ x i := by
  apply Classical.byContradiction
  intro no
  have top (i : Nat) (hi : i ≤ n) : y i ≤ 0 := by
    induction i with
    | zero => exact c.above
    | succ i ih =>
      apply c.support i hi (ih (by omega))
      have := c.east (i+1) hi
      have h : x (i+1) < 2989*256 := by
        have : ¬ 2989*256 ≤ x (i+1) := fun bad => no ⟨i+1,hi,bad⟩
        omega
      constructor <;> omega
  exact absurd c.below (by have := top n (by omega); omega)

/-- Allow full running speed after the entrance fall, even on the lift. -/
def Route (ticks : Nat) :=
  ∃ (t n origin pipe : Nat) (x y v : Nat → Int) (d : Int),
    t+n = ticks ∧ 50 ≤ t ∧ Stretch 50 (fun i => Offsets.drop i / 256) d ∧
    x 0 ≤ 40*256 + d + 640*((t : Int)-50) ∧ x 0 ≤ 2800*256 ∧
    Crossing x y n ∧ Turn.Motion x v n ∧ x n = pipe ∧ Mouth.Entry ticks origin pipe

theorem lower (r : Route ticks) : 1273 ≤ ticks := by
  by_cases early : ticks ≤ 1272
  case neg => omega
  obtain ⟨t,n,origin,pipe,x,y,v,d,time,fall,w,start,limit,c,m,finish,e⟩ := r
  have := Mouth.bounds e early
  obtain ⟨j,hj,high⟩ := edge c
  obtain ⟨p,hp,h⟩ := peak x n
  have := h j hj
  have pos : 0 < p := by
    by_cases z : p = 0
    · subst p
      omega
    omega
  have turn : p < n := by
    by_cases z : p = n
    · subst p
      omega
    omega
  have prev := h (p-1) (by omega)
  have step := m.dx (p-1) (by omega)
  rw [show p-1+1 = p by omega] at step
  have := h (p+1) turn
  have := m.dx p turn
  -- 173 is the distance from the minimum scroll origin to the roof edge.
  have route : Turn.Route n 173 x v :=
    ⟨m,limit,by decide,⟨p,turn,by omega,by omega,by omega⟩,by omega⟩
  have bound := Turn.threshold route (t := t) (by omega)
  unfold Turn.loss at bound
  rw [stretch_iff,show span 50 (fun i => Offsets.drop i / 256) = 14368 by decide] at w
  omega

end Speedrun.Warps.Ceiling
#print axioms Speedrun.Warps.Ceiling.lower
