import Speedrun.BonusWall

namespace Speedrun.World11.Bonus

/-- Movement before the first jump. In the entrance fall facing stays
right. Above the 255 + 304 reset range, positive speed therefore
costs at most one walking adder per tick. The first grounded update
can use the running table. Allow doubled running gain thereafter. -/
structure RunIn (x v : Nat → Int) (launch : Nat) : Prop where
  start : x 0 = 24 * 256
  rest : v 0 = 0
  landed : 34 ≤ launch
  retreat : ∀ k < 12, x (k+1) ≥ x k + 16 * ((-304 * ((k : Int)+1)) / 256)
  fall : ∀ k < 34, v (k+1) ≤ 559 ∨ v (k+1) ≤ v k + 152
  ground : ∀ k, 34 ≤ k → k < launch →
    v (k+1) ≤ 711 ∨ v (k+1) ≤ v k + (if k = 34 then 228 else 456)
  integrate : ∀ k < launch, 560 ≤ v (k+1) → x k + 16 * (v (k+1) / 256) ≤ x (k+1)

private def retreatX : Nat → Int
  | 0 => 24 * 256
  | k+1 => retreatX k + 16 * ((-304 * ((k : Int)+1)) / 256)

private def buildX (extra : Int) : Nat → Int
  | 0 => 4560
  | k+1 => buildX extra k + 16 * ((548 + extra + 152 * ((k : Int)+1)) / 256)

private def sprintX (duration : Nat) : Nat → Int
  | 0 => 0
  | k+1 => sprintX duration k +
      16 * ((6400 - 456 * ((duration : Int) - (k+1 : Nat))) / 256)

private theorem run_in_distance (p : RunIn x v n) (bonus : 0 ≤ extra)
    (required : 3892 + extra ≤ v 34) : buildX extra 22 ≤ x 34 := by
  have retreat (k : Nat) (early : k ≤ 12) : retreatX k ≤ x k := by
    induction k with
    | zero => rw [p.start]; decide
    | succ k ih =>
      have prev := ih (by omega)
      have step := p.retreat k (by omega)
      rw [retreatX]
      omega
  have need (j : Nat) (hj : j ≤ 22) : 3892 + extra - 152 * (j : Int) ≤ v (34-j) := by
    induction j with
    | zero => simpa using required
    | succ j ih =>
      have prev := ih (by omega)
      have step := p.fall (34-(j+1)) (by omega)
      rw [show 34-(j+1)+1 = 34-j by omega] at step
      omega
  have dist (j : Nat) (hj : j ≤ 22) : buildX extra j ≤ x (12+j) := by
    induction j with
    | zero =>
      have prev := retreat 12 (by decide)
      rw [show retreatX 12 = 4560 by decide] at prev
      exact prev
    | succ j ih =>
      have prev := ih (by omega)
      have speed := need (21-j) (by omega)
      rw [show 34-(21-j) = 12+j+1 by omega] at speed
      have launch := p.landed
      have step := p.integrate (12+j) (by omega) (by omega)
      rw [buildX, ← Nat.add_assoc]
      omega
  exact dist 22 (by decide)

/-- To launch rightward at speed 25 by tick 40, the necessary
acceleration alone has already carried Mario to X ≥ 37.0625. -/
theorem sprint_position (p : RunIn x v n) (early : n ≤ 40) (fast : 6400 ≤ v n) :
    37 ≤ n ∧ 9488 ≤ x n := by
  have start := p.landed
  have ceiling (k : Nat) (h : k ≤ 34) : v k ≤ 407 + 152 * (k : Int) := by
    induction k with
    | zero => rw [p.rest]; decide
    | succ k ih =>
      have prev := ih (by omega)
      have step := p.fall k (by omega)
      omega
  have back (k : Nat) (h : k ≤ n - 34) :
      6400 - 456 * (k : Int) ≤ v (n-k) := by
    induction k with
    | zero => simpa using fast
    | succ k ih =>
      have next := ih (by omega)
      have step := p.ground (n-(k+1)) (by omega) (by omega)
      rw [show n-(k+1)+1 = n-k by omega] at step
      split at step <;> omega
  have bound := ceiling 34 (by decide)
  have need := back (n-34) (by omega)
  rw [show n-(n-34) = 34 by omega] at need
  have next := back (n-35) (by omega)
  rw [show n-(n-35) = 35 by omega] at next
  have first := p.ground 34 (by decide) (by omega)
  simp at first
  have late : 37 ≤ n := by omega
  let extra := 456 * (40 - (n : Int))
  have position := run_in_distance (extra := extra) p (by unfold extra; omega)
    (by unfold extra; omega)
  have dist (k : Nat) (h : k ≤ n-34) :
      buildX extra 22 + sprintX (n-34) k ≤ x (34+k) := by
    induction k with
    | zero => simpa [sprintX] using position
    | succ k ih =>
      have prev := ih (by omega)
      have speed := back (n-(34+k+1)) (by omega)
      rw [show n-(n-(34+k+1)) = 34+k+1 by omega] at speed
      have step := p.integrate (34+k) (by omega) (by omega)
      rw [sprintX, ← Nat.add_assoc 34]
      omega
  have total := dist (n-34) (by omega)
  rw [Nat.add_sub_of_le start] at total
  have minDist : 9488 ≤ buildX extra 22 + sprintX (n-34) (n-34) := by
    unfold extra
    have : n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  exact ⟨late, by omega⟩

open NES

/-- A collision clears integer speed but can leave a large saved
magnitude until friction runs again. -/
def Slowed (s : Air) : Prop := s.low ∨ signedByte s.velocity.speed = 0

theorem slowed_step (slow : Slowed s) (step : Air.step s t) :
    Slowed t ∧ t.x ≤ s.x + 384 := by
  rcases slow with low | stopped
  · have h := Air.advance low step
    exact ⟨.inl h.1, h.2⟩
  obtain ⟨w, update, reset, pos⟩ := step
  rcases update with ⟨rfl, _⟩ | ⟨fast,turn,mask,rfl,mag⟩
  · rw [stopped] at pos
    refine ⟨.inr ?_, by omega⟩
    rcases reset with same | zero
    · rw [same, stopped]
    · rw [zero]; decide
  have limit : s.velocity.bounded false := by simp [Velocity.bounded, stopped, speedLimit]
  let mode := if 25 ≤ s.absolute then Pace.run else Pace.walk
  have gain := s.velocity.friction_gain mode fast false turn mask limit
  have brake := (s.velocity.friction_brake mode fast false turn mask limit
    (by simp [Velocity.units, stopped])).1
  unfold mode at gain brake
  simp only [Velocity.units, stopped] at gain
  refine ⟨.inl ⟨by omega, ?_⟩, by omega⟩
  rcases reset with same | zero
  · rw [same]; omega
  · rw [zero]; decide

/-- Retaining a positive integer speed through a wall check means
there was no push. -/
def RunningCall (s t : Air) : Prop :=
  Air.step s t ∧ (25 ≤ signedByte t.velocity.speed → s.x + 400 ≤ t.x)

theorem running_call (fast : 25 ≤ signedByte s.velocity.speed)
    (cap : s.velocity.bounded false) (step : RunningCall s t) :
    Slowed t ∨ (25 ≤ signedByte t.velocity.speed ∧ s.x + 400 ≤ t.x) := by
  by_cases positive : 25 ≤ signedByte t.velocity.speed
  · exact .inr ⟨positive, step.2 positive⟩
  left
  obtain ⟨⟨w, update, reset, _⟩, _⟩ := step
  rcases reset with same | zero
  · rw [same] at positive
    rcases update with ⟨rfl, _⟩ | ⟨f,turn,mask,rfl,mag⟩
    · omega
    have brake := (s.velocity.friction_brake (if 25 ≤ s.absolute then .run else .walk)
      f false turn mask cap (by unfold Velocity.units; omega)).1
    left
    unfold Air.low
    rw [same]
    omega
  · right; rw [zero]; decide

def fastY (hold k : Nat) : Int := 176 * 256 + ((launch hold).after k).y

private theorem fast_window (lo : 1 ≤ hold) (hi : hold ≤ 32) :
    136 * 256 ≤ fastY hold 9 ∧ fastY hold 9 < 176 * 256 ∧
    ∀ k < 14, canLand ⟨fastY hold k, ((launch hold).after k).v⟩ = false := by
  have table : (List.range 32).all (fun j =>
      decide (136 * 256 ≤ fastY (j+1) 9 ∧ fastY (j+1) 9 < 176 * 256) &&
      (List.range 14).all (fun k =>
        !canLand ⟨fastY (j+1) k, ((launch (j+1)).after k).v⟩)) = true := by
    decide +kernel
  have ok := List.all_eq_true.mp table (hold-1) (List.mem_range.mpr (by omega))
  rw [show hold-1+1 = hold by omega] at ok
  simp [List.all_eq_true] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

structure Sprint (start : Nat) (s : Nat → Air) (hold : Nat) : Prop where
  run : ∃ x v, RunIn x v start ∧ x start = (s 0).x ∧ v start = (s 0).velocity.units
  initial : 25 ≤ signedByte (s 0).velocity.speed ∨ (37 ≤ start ∧ Slowed (s 0))
  duration : 1 ≤ hold ∧ hold ≤ 32
  bounded : ∀ i < 14, (s i).velocity.bounded false
  move : ∀ i < 14,
    (∀ j ≤ i, canLand ⟨fastY hold j, ((launch hold).after j).v⟩ = false) →
    RunningCall (s i) (s (i+1))
  wall : 136 * 256 ≤ fastY hold 9 → fastY hold 9 < 176 * 256 →
    (s 9).x < 51 * 256 ∨ ((s 9).x < 51 * 256 + 384 ∧ (s 9).velocity.speed = 0)

theorem early_stop (p : Sprint start s hold) (early : start ≤ 40) :
    37 ≤ start ∧ (s 14).x < 60 * 256 ∧ (s 14).velocity.units ≤ 6399 := by
  obtain ⟨x,v,run,pos,vel⟩ := p.run
  have launch : (37 ≤ start ∧ 9488 ≤ (s 0).x ∧ 25 ≤ signedByte (s 0).velocity.speed) ∨
      (37 ≤ start ∧ Slowed (s 0)) := by
    rcases p.initial with right | stale
    · obtain ⟨late, bound⟩ := sprint_position run early (by rw [vel]; unfold Velocity.units; omega)
      exact .inl ⟨late, pos ▸ bound, right⟩
    · exact .inr stale
  have late : 37 ≤ start := by omega
  obtain ⟨lower, upper, clear⟩ := fast_window p.duration.1 p.duration.2
  have wall := p.wall lower upper
  have step (i : Nat) (hi : i < 14) := p.move i hi (fun j hj => clear j (by omega))
  have retained (i : Nat) (hi : i ≤ 9) :
      Slowed (s i) ∨ (25 ≤ signedByte (s i).velocity.speed ∧
        9488 + 400 * (i : Int) ≤ (s i).x) := by
    induction i with
    | zero =>
      rcases launch with ⟨_,bound,right⟩ | ⟨_,slow⟩
      · exact .inr ⟨right, by simpa using bound⟩
      · exact .inl slow
    | succ i ih =>
      rcases ih (by omega) with slow | ⟨fast, gain⟩
      · exact .inl (slowed_step slow (step i (by omega)).1).1
      rcases running_call fast (p.bounded i (by omega)) (step i (by omega)) with slow | ⟨v', dx⟩
      · exact .inl slow
      · exact .inr ⟨v', by omega⟩
  have stopped : Slowed (s 9) := by
    rcases retained 9 (by decide) with slow | ⟨speed, reach⟩
    · exact slow
    rcases wall with far | ⟨_, zero⟩
    · omega
    · rw [zero] at speed; contradiction
  have tail (j : Nat) (hj : j ≤ 5) :
      Slowed (s (9+j)) ∧ (s (9+j)).x < 51 * 256 + 384 + 384 * (j : Int) := by
    induction j with
    | zero => exact ⟨stopped, by simp; omega⟩
    | succ j ih =>
      obtain ⟨slow, prev⟩ := ih (by omega)
      obtain ⟨next, dx⟩ := slowed_step slow (step (9+j) (by omega)).1
      rw [← Nat.add_assoc]
      exact ⟨next, by omega⟩
  have final := tail 5 (by decide)
  simp only [Nat.reduceAdd, Slowed, Air.low] at final
  unfold Velocity.units
  omega

/-- The same platform crossing bound applies if the first jump used
the fast class. A late jump can spend the entire tail at full speed. -/
theorem platform_of_sprint (p : Sprint start s hold) (path : Nat → Dash.Sample)
    (pos : (path 0).x = (s 14).x) (vel : (path 0).v = (s 14).velocity.units)
    (steps : ∀ i < n, Dash.Step (22+i) (path i) (path (i+1)))
    (goal : 173 * 256 ≤ (path n).x) (time : start + 14 + n ≤ ticks) :
    Platform ticks := by
  by_cases early : start ≤ 40
  · obtain ⟨late, x, v⟩ := early_stop p early
    refine .inl ⟨start+8, n, fun k => (s 14).x - 384*(6 - (k : Int)), path,
      by omega, by dsimp only; omega, ?_, by dsimp only; omega, by omega, steps, goal, by omega⟩
    intro i _
    dsimp only
    omega
  obtain ⟨lower, upper, clear⟩ := fast_window p.duration.1 p.duration.2
  have wall := p.wall lower upper
  have tail (j : Nat) (hj : j ≤ 5) :
      (s (9+j)).x < 51 * 256 + 384 + 640 * (j : Int) := by
    induction j with
    | zero => simp; omega
    | succ j ih =>
      have prev := ih (by omega)
      obtain ⟨⟨w, update, _, dx⟩, _⟩ :=
        p.move (9+j) (by omega) (fun i hi => clear i (by omega))
      have cap : w.bounded false := by
        rcases update with ⟨rfl, _⟩ | ⟨f,t,m,rfl,_⟩
        · exact p.bounded _ (by omega)
        · exact Velocity.friction_bounded _ _ _ _ _ _ _ (p.bounded _ (by omega))
      simp [Velocity.bounded, speedLimit] at cap
      rw [← Nat.add_assoc]
      omega
  have last := tail 5 (by decide)
  simp only [Nat.reduceAdd] at last
  have reach (k : Nat) (hk : k ≤ n) : (path k).x ≤ (path 0).x + 640 * (k : Int) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have dx := (steps k (by omega)).1
      omega
  have := reach n (by omega)
  exact .inr ⟨start+14,n,(s 14).x,by omega,by omega,by omega,time⟩

end Speedrun.World11.Bonus

#print axioms Speedrun.World11.Bonus.sprint_position
#print axioms Speedrun.World11.Bonus.early_stop
#print axioms Speedrun.World11.Bonus.platform_of_sprint
