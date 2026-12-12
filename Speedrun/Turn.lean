import Std

namespace Speedrun.Warps.Turn

/-- X in subpixels, v in 1/256 of a speed byte, after friction.
Allow any table and an instant skid reset below speed 11. Walking
clipping can cut a large positive speed to 24 in one call. -/
structure Motion (x v : Nat → Int) (n : Nat) : Prop where
  dx : ∀ i < n, x (i+1) = x i + 16 * (v (i+1) / 256)
  cap : ∀ i < n, -40 ≤ v (i+1) / 256 ∧ v (i+1) / 256 ≤ 40
  brake : ∀ i < n, v (i+1) < 6144 → v i ≤ max 2815 (v (i+1) + 456)
  left : ∀ i < n, min 0 (v i) - 456 ≤ v (i+1)

theorem distance (m : Motion x v n) (a b : Nat) (order : a ≤ b) (endpt : b ≤ n) :
    x b - x a ≤ 640*((b : Int)-a) ∧ x a - x b ≤ 640*((b : Int)-a) := by
  induction order with
  | refl => omega
  | @step j _ ih =>
    rw [Nat.succ_eq_add_one]
    have := ih (by omega)
    have := m.dx j endpt
    have := m.cap j endpt
    omega

/-- Excess time expressed as missing subpixels relative to the cap. -/
def slowing : Nat → Int
  | 0 => 0
  | k+1 => slowing k + (640 - 16 * ((2815+456*(k : Int))/256))

def reversing : Nat → Int
  | 0 => 0
  | k+1 => reversing k + (640 + 16 * ((-456*((k : Int)+1))/256))

/-- Count backwards from the last nonnegative speed. The ninth
movement may already have a speed byte of 25. -/
theorem approach (m : Motion x v n) (turn : p < n) (neg : v (p+1) < 0)
    (room : 9 ≤ p) : x p - x 0 + 3232 ≤ 640*(p : Int) := by
  have speed (i : Nat) (hi : i ≤ 8) : v (p-i) ≤ 2815+456*(i : Int) := by
    induction i with
    | zero =>
      have := m.brake p turn (by omega)
      simp only [Nat.sub_zero]
      omega
    | succ i ih =>
      have prev := ih (by omega)
      have eq : p-(i+1)+1 = p-i := by omega
      have := m.brake (p-(i+1)) (by omega) (by rw [eq]; omega)
      rw [eq] at this
      omega
  have cost (i : Nat) (hi : i ≤ 9) :
      x p - x (p-i) + slowing i ≤ 640*(i : Int) := by
    induction i with
    | zero => simp [slowing]
    | succ i ih =>
      have prev := ih (by omega)
      have := speed i (by omega)
      have step := m.dx (p-(i+1)) (by omega)
      rw [show p-(i+1)+1 = p-i by omega] at step
      rw [slowing]
      omega
  have last := cost 9 (by decide)
  rw [show slowing 9 = 3232 by decide] at last
  have := distance m 0 (p-9) (by omega) (by omega)
  omega

theorem return_cost (m : Motion x v n) (nonneg : 0 ≤ v p) (room : p+21 ≤ n) :
    x p - x n + 6688 ≤ 640*((n : Int)-p) := by
  have cost (i : Nat) (hi : i ≤ 21) :
      -456*(i : Int) ≤ v (p+i) ∧ x p - x (p+i) + reversing i ≤ 640*(i : Int) := by
    induction i with
    | zero => simp [reversing,nonneg]
    | succ i ih =>
      have prev := ih (by omega)
      have := m.left (p+i) (by omega)
      have := m.dx (p+i) (by omega)
      rw [← Nat.add_assoc, reversing]
      omega
  have first := cost 21 (by decide)
  rw [show reversing 21 = 6688 by decide] at first
  have := distance m (p+21) n room (by omega)
  omega

/-- At a checkpoint t ticks after first control the camera lead
is an integer pixel count. The path still needs to carry this lead
to scroll 2816, then come back into the first warp pipe. -/
structure Route (n lead : Nat) (x v : Nat → Int) : Prop where
  motion : Motion x v n
  start : x 0 ≤ 2800*256
  offset : 112 ≤ lead
  apex : ∃ p < n, (2816 + (lead : Int))*256 ≤ x p ∧ 0 ≤ v p ∧ v (p+1) < 0
  pipe : x n < 2861*256

def loss (t lead : Nat) (pos : Int) :=
  640*(t : Int) + 512*(lead : Int) - pos

theorem threshold {t : Nat} (route : Route n lead x v) (earlier : t+n ≤ 1272) :
    loss t lead (x 0) < 94784 := by
  obtain ⟨m,start,offset,⟨p,turn,high,nonneg,neg⟩,pipe⟩ := route
  have := distance m 0 p (by omega) (by omega)
  have := distance m p n (by omega) (by omega)
  have := approach m turn neg (by omega)
  have := return_cost m nonneg (by omega)
  unfold loss
  omega

end Speedrun.Warps.Turn
#print axioms Speedrun.Warps.Turn.threshold
