import Speedrun.Dash

namespace Speedrun.World11.Bonus

/-- Ordinary fast jump from the raised bricks. Y is relative to the
top standing position at 128 and includes the fractional byte. -/
structure Flight where
  y : Int
  v : Int
  hold : Nat

def Flight.step (s : Flight) : Flight :=
  let w := s.v + (if s.hold = 0 then 144 else 40)
  ⟨s.y + s.v, if 1024 ≤ w ∧ 128 ≤ w % 256 then 1024 else w, s.hold - 1⟩

def Flight.after (s : Flight) : Nat → Flight
  | 0 => s
  | n+1 => s.step.after n

/-- First tick back at or below the launch height. The fuel bounds
the computation only. The certificate below checks it suffices. -/
def crossing (s : Flight) : Nat → Nat
  | 0 => 0
  | n+1 => if s.step.y < 0 then 1 + crossing s.step n else 1

def launch (hold : Nat) : Flight := ⟨0,-1280,hold⟩

def verified (hold : Nat) : Bool :=
  let s := launch hold
  let t := s.after (crossing s 58)
  decide (0 ≤ t.y ∧ t.y < 1024 ∧ t.v = 1024 ∧ t.hold = 0)

set_option maxRecDepth 4096 in
private theorem checked : (List.range 32).all (fun i => verified (i+1)) = true := by
  decide +kernel

theorem crossing_state (lo : 1 ≤ hold) (hi : hold ≤ 32) :
    let s := launch hold
    let t := s.after (crossing s 58)
    0 ≤ t.y ∧ t.y < 1024 ∧ t.v = 1024 ∧ t.hold = 0 := by
  have h := List.all_eq_true.mp checked (hold-1) (List.mem_range.mpr (by omega))
  rw [show hold - 1 + 1 = hold by omega] at h
  exact of_decide_eq_true h

theorem before_crossing (s : Flight) (n i : Nat)
    (positive : 0 < i) (early : i < crossing s n) : (s.after i).y < 0 := by
  induction n generalizing i s with
  | zero => simp [crossing] at early
  | succ k ih =>
    rw [crossing] at early
    split at early
    · rename_i below
      cases i with
      | zero => omega
      | succ j =>
        rw [Flight.after]
        by_cases z : j = 0
        · subst j; exact below
        exact ih s.step j (by omega) (by omega)
    · omega

theorem Flight.after_add (s : Flight) (m n : Nat) :
    s.after (m+n) = (s.after m).after n := by
  induction m generalizing s with
  | zero => simp [after]
  | succ m ih => rw [Nat.succ_add, after, after, ih]

theorem coast (s : Flight) (speed : s.v = 1024) (fall : s.hold = 0) (n : Nat) :
    (s.after n).y = s.y + 1024 * (n : Int) := by
  induction n generalizing s with
  | zero => simp [Flight.after]
  | succ k ih =>
    rw [Flight.after, ih s.step (by simp [Flight.step, speed, fall])
      (by simp [Flight.step, fall])]
    simp only [Flight.step, speed]
    omega

theorem floor_time (lo : 1 ≤ hold) (hi : hold ≤ 32)
    (floor : 48 * 256 ≤ ((launch hold).after n).y) :
    crossing (launch hold) 58 + 12 ≤ n := by
  let c := crossing (launch hold) 58
  have late : c ≤ n := by
    cases n with
    | zero => simp [Flight.after, launch] at floor
    | succ k =>
      by_cases h : k+1 < c
      · have neg := before_crossing (launch hold) 58 (k+1) (by omega) h
        omega
      · omega
  obtain ⟨_, low, speed, fall⟩ := crossing_state lo hi
  rw [← Nat.add_sub_of_le late, Flight.after_add, coast _ speed fall] at floor
  unfold c at *
  omega

/-- Six walking-speed calls from the side of the brick wall, followed
by the same relaxed acceleration as the last part of Dash. Index 22
selects the first post-landing rule, independent of the room clock. -/
def Accelerating (ticks : Nat) : Prop :=
  ∃ (side n : Nat) (x : Nat → Int) (path : Nat → Dash.Sample),
    45 ≤ side ∧ x 0 < 51 * 256 ∧
    (∀ i < 6, x (i+1) ≤ x i + 24 * 16) ∧
    (path 0).x = x 6 ∧ (path 0).v ≤ 6399 ∧
    (∀ i < n, Dash.Step (22+i) (path i) (path (i+1))) ∧
    173 * 256 ≤ (path n).x ∧ side + 6 + n ≤ ticks

private theorem gain (path : Nat → Dash.Sample)
    (init : (path 0).v ≤ 6399)
    (steps : ∀ i < n, Dash.Step (22+i) (path i) (path (i+1))) :
    (path n).x - (path 0).x ≤ Dash.reach (22+n) - Dash.reach 22 ∧
    (0 < n → 22+n < 32 → (path n).v ≤ Dash.ceiling (22+n) (path n).kind) := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨distance, speed⟩ := ih (fun i h => steps i (by omega))
    have step := steps k (by omega)
    cases k with
    | zero =>
      have first := (step.2 (by decide)).1
      change Dash.late (path 0) (path 1) at first
      have v : (path 1).v ≤ Dash.ceiling 23 (path 1).kind := by
        cases a : (path 0).kind <;> cases b : (path 1).kind <;>
          simp [Dash.late, Dash.ceiling, a, b] at first ⊢ <;> omega
      have dx := (step.2 (by decide)).2
      have top : (path 1).v ≤ 6855 := by
        simp [Dash.ceiling] at v
        omega
      have exactGain : Dash.reach 23 - Dash.reach 22 = 416 := by decide
      simp only [Nat.reduceAdd] at dx ⊢
      exact ⟨by omega, fun _ _ => v⟩
    | succ j =>
      let shift := (path 0).x - Dash.reach 22
      let move := fun s : Dash.Sample => {s with x := s.x - shift}
      have translated : Dash.Step (22+(j+1)) (move (path (j+1))) (move (path (j+1+1))) := by
        refine ⟨?_, fun h => ⟨(step.2 h).1, ?_⟩⟩
        · have cap := step.1
          simp only [move]
          omega
        · have dx := (step.2 h).2
          simp only [move]
          omega
      obtain ⟨pos, vel⟩ := Dash.advance _ (move (path (j+1))) (move (path (j+1+1))) (by simp only [move, shift]; omega)
        (speed (by omega)) translated
      simp only [move, shift] at pos
      rw [← Nat.add_assoc 22 (j+1) 1]
      exact ⟨by omega, fun _ => vel⟩

theorem accelerating_time (p : Accelerating ticks) : 99 ≤ ticks := by
  obtain ⟨side, n, x, path, start, wall, walk, eq, init, steps, goal, elapsed⟩ := p
  have approach : ∀ i ≤ 6, x i ≤ x 0 + 384 * (i : Int) := by
    intro i hi
    induction i with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have dx := walk k (by omega)
      omega
  have entry := approach 6 (by decide)
  have distance := (gain path init steps).1
  have base : Dash.reach 22 = 14848 := by decide
  by_cases short : n < 10
  · have coarse : ∀ i ≤ n, (path i).x ≤ (path 0).x + 640 * (i : Int) := by
      intro i hi
      induction i with
      | zero => simp
      | succ k ih =>
        have prev := ih (by omega)
        have cap := (steps k (by omega)).1
        omega
    have := coarse n (by omega)
    omega
  · have tail := Dash.tail (n-10)
    rw [show 32 + (n-10) = 22+n by omega] at tail
    omega

/-- A late departure can use the running cap immediately. -/
def Platform (ticks : Nat) : Prop :=
  Accelerating ticks ∨
    ∃ (k n : Nat) (x : Int), 55 ≤ k ∧ x < 65 * 256 ∧
      173 * 256 ≤ x + 640 * (n : Int) ∧ k + n ≤ ticks

theorem platform_time (p : Platform ticks) : 99 ≤ ticks := by
  rcases p with run | ⟨_, _, _, _, _, _, _⟩
  · exact accelerating_time run
  · omega

def Room (ticks : Nat) : Prop :=
  ∃ start hold n, 1 ≤ hold ∧ hold ≤ 32 ∧
    Platform (start + crossing (launch hold) 58) ∧
    48 * 256 ≤ ((launch hold).after n).y ∧ start + n ≤ ticks

theorem room_time (room : Room ticks) : 111 ≤ ticks := by
  obtain ⟨start, hold, n, lo, hi, platform, floor, clock⟩ := room
  have horizontal := platform_time platform
  have vertical := floor_time lo hi floor
  omega

end Speedrun.World11.Bonus

#print axioms Speedrun.World11.Bonus.floor_time
#print axioms Speedrun.World11.Bonus.room_time
