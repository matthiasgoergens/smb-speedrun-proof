import Std

namespace Speedrun.World11.Dash

/-- During the opening, separate non-right facing jumps from ordinary
non-right facing movement. A jump launched on tick one faces right. -/
inductive Kind where
  | right | other | jump
  deriving DecidableEq, Repr

structure Sample where
  x : Int
  v : Int
  kind : Kind
  deriving Repr

open Kind

/-- Upper bounds on packed velocity. Index k counts completed moves. -/
def ceiling (k : Nat) (kind : Kind) : Int :=
  let n : Int := k
  if k = 0 then 0
  else if k = 1 then 304
  else if k ≤ 22 then
    match kind with
    | right => max (228*n + 304) (304*n - 608)
    | other => if k = 2 then 532 else max 711 (304*n - 760)
    | jump => min 6399 (304*n)
  else if k = 23 then (if kind = right then 6855 else 6399)
  else if k = 24 then (if kind = right then 7083 else 6703)
  else if k = 25 then (if kind = right then 7311 else 7159)
  else 7615 + 456*(n - 26)

/-- Over-approximation of the small-player opening on unobstructed ground.
Small results include skid resets and direction changes around zero.
A low-speed non-right jump retains its facing until at least tick 22. -/
def early (k : Nat) (s t : Sample) : Prop :=
  t.v ≤ (if k = 1 then 532 else 711) ∨
  match t.kind with
  | right => s.kind ≠ jump ∧ t.v ≤ s.v + (if s.kind = right then 228 else 456)
  | other => s.kind ≠ jump ∧
      ((s.kind = other ∧ t.v ≤ s.v) ∨
        (2816 ≤ s.v ∧ t.v ≤ s.v + (if s.kind = right then 152 else 304)))
  | jump => s.kind ≠ right ∧ t.v ≤ min 6399 (s.v + 304)

/-- After tick 22 allow immediate landings and new jumps. A change away
from facing right either clamps to walking speed or costs friction. -/
def late (s t : Sample) : Prop :=
  t.v ≤ 6399 ∨
  if s.kind = right then
    t.v ≤ s.v + (if t.kind = right then 228 else -152)
  else if t.kind = right ∨ 6400 ≤ s.v then t.v ≤ s.v + 456
  else False

def update (k : Nat) (s t : Sample) : Prop :=
  if k = 0 then t.v ≤ 304
  else if k < 22 then early k s t
  else if k < 26 then late s t
  else t.v ≤ max 0 s.v + 456

theorem update_ceiling (k : Nat) (s t : Sample)
    (prev : s.v ≤ ceiling k s.kind) (step : update k s t) :
    t.v ≤ ceiling (k+1) t.kind := by
  unfold update at step
  split at step
  · subst k
    exact step
  split at step
  · cases hs : s.kind <;> cases ht : t.kind <;>
      simp [early, ceiling, hs, ht] at step prev ⊢ <;> omega
  split at step
  · cases hs : s.kind <;> cases ht : t.kind <;>
      simp [late, ceiling, hs, ht] at step prev ⊢ <;> omega
  · simp only [ceiling] at *
    omega

end Speedrun.World11.Dash

namespace Speedrun.World11.Dash
open Kind

def fastest (k : Nat) : Int :=
  max (ceiling k right) (max (ceiling k other) (ceiling k jump))

def reach : Nat → Int
  | 0 => 10240
  | k+1 => reach k + min 640 (16 * (fastest (k+1) / 256))

/-- Speed is sampled after friction. Charge no backwards movement. After
the opening allow any net advance up to the regional running cap. -/
def Step (k : Nat) (s t : Sample) : Prop :=
  t.x - s.x ≤ 640 ∧ (k < 32 → update k s t ∧ t.x - s.x ≤ max 0 (16 * (t.v / 256)))

theorem advance (k : Nat) (s t : Sample) (before : s.x ≤ reach k)
    (velocity : k < 32 → s.v ≤ ceiling k s.kind) (step : Step k s t) :
    t.x ≤ reach (k+1) ∧ (k+1 < 32 → t.v ≤ ceiling (k+1) t.kind) := by
  rw [reach]
  obtain ⟨cap, h⟩ := step
  by_cases small : k < 32
  · obtain ⟨u, dx⟩ := h small
    have next := update_ceiling k s t (velocity small) u
    have top : t.v ≤ fastest (k+1) := by
      unfold fastest
      cases ht : t.kind <;> rw [ht] at next <;> omega
    have pos : 0 ≤ fastest (k+1) := by
      simp [fastest, ceiling]
      omega
    exact ⟨by omega, fun _ => next⟩
  · have high : 10240 ≤ fastest (k+1) := by
      simp [fastest, ceiling]
      omega
    omega

theorem tail (k : Nat) : reach (32+k) = 20016 + 640 * (k : Int) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc, reach, ih]
    simp [fastest, ceiling]
    omega

theorem bound (path : Nat → Sample) (n : Nat)
    (start : (path 0).x ≤ 10240) (rest : (path 0).v ≤ 0)
    (steps : ∀ k < n, Step k (path k) (path (k+1))) :
    (path n).x ≤ reach n ∧ (n < 32 → (path n).v ≤ ceiling n (path n).kind) := by
  induction n with
  | zero => exact ⟨start, fun _ => rest⟩
  | succ k ih =>
    have prev := ih fun i hi => steps i (by omega)
    exact advance k _ _ prev.1 prev.2 (steps k (by omega))

theorem pipe_bound (path : Nat → Sample) (n : Nat)
    (start : (path 0).x ≤ 10240) (rest : (path 0).v ≤ 0)
    (steps : ∀ k < n, Step k (path k) (path (k+1)))
    (pipe : 0x39400 ≤ (path n).x) : 368 ≤ n := by
  have pos := (bound path n start rest steps).1
  by_cases small : n < 32
  · have coarse : reach n ≤ 10240 + 640 * (n : Int) := by
      clear steps pipe pos small
      induction n with
      | zero => decide
      | succ k ih => rw [reach]; omega
    omega
  · have eq := tail (n-32)
    rw [show 32 + (n-32) = n by omega] at eq
    omega

end Speedrun.World11.Dash

#print axioms Speedrun.World11.Dash.pipe_bound

namespace Speedrun.World11.Dash

instance (k : Nat) (s t : Sample) : Decidable (early k s t) := by
  unfold early
  cases t.kind <;> infer_instance

instance (s t : Sample) : Decidable (late s t) := by
  unfold late
  infer_instance

instance (k : Nat) (s t : Sample) : Decidable (update k s t) := by
  unfold update
  infer_instance

instance (k : Nat) (s t : Sample) : Decidable (Step k s t) := by
  unfold Step
  infer_instance

end Speedrun.World11.Dash
