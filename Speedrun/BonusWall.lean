import Speedrun.BonusExits

namespace Speedrun.World11.Bonus
open NES

/-- Packed Y and signed vertical velocity before the floor snap.
The test on the fractional byte also applies when speed exceeds 4. -/
structure Vertical where
  y : Int
  v : Int

def Vertical.step (s : Vertical) (gravity : Int) : Vertical :=
  let w := s.v + gravity
  ⟨s.y + s.v, if 1024 ≤ w ∧ 128 ≤ w % 256 then 1024 else w⟩

/-- Ordinary NTSC bonus-room entrance at first control. -/
def entry : Nat → Vertical
  | 0 => ⟨48 * 256 + 104, 600⟩
  | k+1 => (entry k).step 40

theorem first_floor (contact : 176 * 256 ≤ (entry k).y) : 34 ≤ k := by
  have table : (List.range 34).all (fun i => decide ((entry i).y < 176 * 256)) = true := by
    decide +kernel
  by_cases early : k < 34
  · have := of_decide_eq_true (List.all_eq_true.mp table k (List.mem_range.mpr early))
    omega
  · omega

/-- First jump from the lower floor, with either non-running gravity
row. Hold lengths beyond 17 are indistinguishable in this prefix. -/
def lift (medium : Bool) (hold : Nat) : Nat → Vertical
  | 0 => ⟨176 * 256, -1024⟩
  | k+1 => (lift medium hold k).step
      (if k < hold then (if medium then 30 else 32) else (if medium then 96 else 112))

/-- A falling foot can land in the first five pixels of the upper
bricks or at the lower floor. -/
def canLand (s : Vertical) : Bool :=
  decide (0 ≤ s.v ∧ ((128 * 256 ≤ s.y ∧ s.y < 133 * 256) ∨ 176 * 256 ≤ s.y))

def checkLift (medium : Bool) (hold : Nat) : Bool :=
  let path := lift medium hold
  decide (136 * 256 ≤ (path 11).y ∧ (path 11).y < 176 * 256) &&
    (List.range 17).all (fun k => !canLand (path k))

set_option maxRecDepth 4096 in
private theorem lift_checked (medium : Bool) (lo : 1 ≤ hold) (hi : hold ≤ 17) :
    136 * 256 ≤ (lift medium hold 11).y ∧ (lift medium hold 11).y < 176 * 256 ∧
    ∀ k < 17, canLand (lift medium hold k) = false := by
  have table : (List.range 17).all (fun i => checkLift medium (i+1)) = true := by
    cases medium <;> decide +kernel
  have ok := List.all_eq_true.mp table (hold-1) (List.mem_range.mpr (by omega))
  rw [show hold-1+1 = hold by omega] at ok
  simp [checkLift, List.all_eq_true] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

/-- The right probe at X + 13 meets the wall. A push can leave
half a pixel of overlap, but then the next velocity starts near zero. -/
def Wall (s : Air) : Prop :=
  s.x < 51 * 256 ∨ (s.x < 51 * 256 + 128 ∧ s.velocity.units ≤ 255)

theorem wall_step (low : s.low) (wall : Wall s) (step : Air.step s t) :
    t.x < 51 * 256 + 384 := by
  rcases wall with far | ⟨pos, stop⟩
  · have := (Air.advance low step).2
    omega
  obtain ⟨w, update, _, dx⟩ := step
  have gain : w.units ≤ max 0 s.velocity.units + 456 := by
    rcases update with ⟨rfl, _⟩ | ⟨fast, turn, mask, rfl, _⟩
    · omega
    have cap : s.velocity.bounded false := by
      obtain ⟨_, lo, hi⟩ := low
      simp [Velocity.bounded, speedLimit]
      omega
    exact s.velocity.friction_gain _ _ _ _ mask cap
  have : w.units ≤ 711 := by omega
  unfold Velocity.units at this
  omega

/-- A jump starting after the entrance fall. Air.step is required only
while the player cannot have landed, including the landing call itself. -/
structure Ascent (beginTick : Nat) (finish : Air) : Prop where
  floor : ∃ k ≤ beginTick, 176 * 256 ≤ (entry k).y
  path : ∃ (medium : Bool) (hold : Nat) (s : Nat → Air),
    1 ≤ hold ∧ hold ≤ 17 ∧ (s 0).low ∧ s 17 = finish ∧
    (∀ i < 17, (∀ j ≤ i, canLand (lift medium hold j) = false) → Air.step (s i) (s (i+1))) ∧
    (136 * 256 ≤ (lift medium hold 11).y → (lift medium hold 11).y < 176 * 256 →
      Wall (s 11))

theorem ascent_bound (a : Ascent start finish) :
    34 ≤ start ∧ finish.x < 60 * 256 ∧ finish.velocity.units ≤ 6399 := by
  obtain ⟨k, later, contact⟩ := a.floor
  have earliest := first_floor contact
  obtain ⟨medium, hold, s, lo, hi, init, rfl, steps, wall⟩ := a.path
  obtain ⟨bottom, top, airborne⟩ := lift_checked medium lo hi
  have move (i : Nat) (h : i < 17) := steps i h fun j hj => airborne j (by omega)
  have bound (i : Nat) (h : i ≤ 17) :
      (s i).low ∧ (12 ≤ i → (s i).x < 51*256 + 384*((i : Int)-11)) := by
    induction i with
    | zero => exact ⟨init, by omega⟩
    | succ i ih =>
      obtain ⟨low, pos⟩ := ih (by omega)
      have step := move i (by omega)
      obtain ⟨next, dx⟩ := Air.advance low step
      refine ⟨next, fun after => ?_⟩
      by_cases first : i = 11
      · subst i
        exact wall_step low (wall bottom top) step
      · omega
  obtain ⟨⟨_, _, speed⟩, pos⟩ := bound 17 (by decide)
  unfold Velocity.units
  omega

/-- Connect the first jump to the crossing argument. The intermediate
linear positions witness the six speed inequalities in Platform.
Only their endpoint is used by the subsequent movement proof. -/
theorem platform_of_ascent (ascent : Ascent start finish) (path : Nat → Dash.Sample)
    (pos : (path 0).x = finish.x) (vel : (path 0).v = finish.velocity.units)
    (steps : ∀ i < n, Dash.Step (22+i) (path i) (path (i+1)))
    (goal : 173 * 256 ≤ (path n).x) (time : start + 17 + n ≤ ticks) :
    Platform ticks := by
  obtain ⟨early, x, v⟩ := ascent_bound ascent
  refine .inl ⟨start+11, n, fun k => finish.x - 384*(6 - (k : Int)), path,
    by omega, by dsimp only; omega, ?_, by dsimp only; omega, by omega, steps, goal, by omega⟩
  intro i _
  dsimp only
  omega

end Speedrun.World11.Bonus

#print axioms Speedrun.World11.Bonus.ascent_bound
#print axioms Speedrun.World11.Bonus.platform_of_ascent
