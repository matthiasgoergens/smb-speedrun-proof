import Speedrun.Dash

namespace Speedrun.Warps.Roof
open World11

/-- Speeds of successive moves, in reverse chronological order. -/
def sumBack (v : Nat → Int) (t : Nat) : Nat → Int
  | 0 => 0
  | i+1 => sumBack v t i + 16 * (v (t-i) / 256)

def ramp (b : Int) : Nat → Int
  | 0 => 0
  | i+1 => ramp b i + 16 * ((b + 416*(i : Int)) / 256)

/-- t is the first frame over the gap, n the pipe entry. The first
eleven falling updates allow one pixel of net rightward push. -/
structure Path (x v : Nat → Int) (t n : Nat) : Prop where
  opening : ∃ s : Nat → Dash.Sample, (s 0).x ≤ 24*256 ∧ (s 0).v ≤ 0 ∧
    (s 32).x = x 32 ∧ ∀ i < 32, Dash.Step i (s i) (s (i+1))
  room : 42 ≤ t
  cruise : ∀ i, 32 ≤ i → i < t → x (i+1) ≤ x i + 640
  brake : ∀ i, t-10 ≤ i → i < t → v (i+1) < 6144 → v i ≤ max 2815 (v (i+1)+416)
  approach : ∀ i, t-10 ≤ i → i < t → x (i+1) ≤ x i + 16*(v (i+1)/256)
  edge : x (t-1) < 957*256 ∧ 957*256 ≤ x t
  clear : 957*256 ≤ x (t+11)
  push : x (t+11) ≤ x (t-1) + sumBack v (t+11) 12 + 256
  fall : ∀ i, t ≤ i → i < t+28 →
    v i - 416 ≤ v (i+1) ∧ -6144 ≤ v (i+1)
  air : ∀ i, t ≤ i → i < t+28 → x i + 16*(v (i+1)/256) ≤ x (i+1)
  land : ∀ i, t+28 ≤ i → i < t+37 →
    v i - 456 ≤ v (i+1) ∧ x i + 16*(v (i+1)/256) ≤ x (i+1)
  duration : t+37 ≤ n
  run : ∀ i, t+37 ≤ i → i < n → x i - 640 ≤ x (i+1)
  pipe : x n < 813*256

variable {x v : Nat → Int} {t n : Nat}

theorem start (p : Path x v t n) (j : Nat) (lo : 32 ≤ j) (hi : j ≤ t) :
    x j ≤ 640*(j : Int) - 4560 := by
  induction lo with
  | refl =>
    obtain ⟨s,h,r,e,steps⟩ := p.opening
    let a (i : Nat) : Dash.Sample := { s i with x := (s i).x + 4096 }
    have := (Dash.bound a 32 (by simp [a]; omega) r (by
      intro i hi
      obtain ⟨b,c⟩ := steps i hi
      exact ⟨by simp [a]; omega,fun h => ⟨(c h).1,by
        have := (c h).2
        simp [a]; omega⟩⟩)).1
    rw [show Dash.reach 32 = 20016 by decide] at this
    simp only [a] at this
    omega
  | @step i h ih =>
    rw [Nat.succ_eq_add_one]
    have := ih (by omega)
    have := p.cruise i h (by omega)
    omega

theorem incoming (p : Path x v t n) (b : Int) (k : Nat)
    (low : 2815 ≤ b) (high : v t ≤ b) (size : k ≤ 10)
    (limit : b + 416*((k : Int)-2) < 6144) :
    957*256 ≤ 640*((t : Int)-k) - 4560 + ramp b k := by
  have room := p.room
  have vel (i : Nat) (h : i < k) : v (t-i) ≤ b + 416*(i : Int) := by
    induction i with
    | zero => simpa using high
    | succ i ih =>
      have := ih (by omega)
      have eq : t-(i+1)+1 = t-i := by omega
      have a := p.brake (t-(i+1)) (by omega) (by omega) (by rw [eq]; omega)
      rw [eq] at a
      omega
  have dist (i : Nat) (h : i ≤ k) : x t ≤ x (t-i) + ramp b i := by
    induction i with
    | zero => simp [ramp]
    | succ i ih =>
      have := ih (by omega)
      have := vel i (by omega)
      have a := p.approach (t-(i+1)) (by omega) (by omega)
      rw [show t-(i+1)+1 = t-i by omega] at a
      rw [ramp]
      omega
  have := dist k (by exact Nat.le_refl _)
  have := start p (t-k) (by omega) (by omega)
  have := p.edge
  omega

theorem clearance (p : Path x v t n) : -2600 ≤ v (t+11) := by
  by_cases h : -2600 ≤ v (t+11)
  · exact h
  have vel (i : Nat) (hi : i ≤ 11) : v (t+11-i) ≤ -2600 + 416*(i : Int) := by
    induction i with
    | zero => simp; omega
    | succ i ih =>
      have := ih (by omega)
      have a := (p.fall (t+11-(i+1)) (by omega) (by omega)).1
      rw [show t+11-(i+1)+1 = t+11-i by omega] at a
      omega
  have upper (i : Nat) (hi : i ≤ 12) : sumBack v (t+11) i ≤ ramp (-2600) i := by
    induction i with
    | zero => simp [sumBack, ramp]
    | succ i ih =>
      have := ih (by omega)
      have := vel i (by omega)
      rw [sumBack, ramp]
      omega
  have a := upper 12 (by exact Nat.le_refl _)
  rw [show ramp (-2600) 12 = -336 by decide] at a
  have := p.clear
  have := p.edge
  have := p.push
  omega

end Speedrun.Warps.Roof
