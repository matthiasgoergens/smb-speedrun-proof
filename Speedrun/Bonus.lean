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

end Speedrun.World11.Bonus

#print axioms Speedrun.World11.Bonus.floor_time
