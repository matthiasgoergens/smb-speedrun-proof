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
    v i - 456 ≤ v (i+1) ∧ x i - 640 ≤ x (i+1) ∧ x i + 16*(v (i+1)/256) ≤ x (i+1)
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

namespace Speedrun.Warps.Roof
variable {x v : Nat → Int} {t n : Nat}

def retreat (b : Int) : Nat → Int
  | 0 => 0
  | i+1 => retreat b i + 16*(max (-6144) (b-416*((i : Int)+1))/256)

def sprint : Nat → Int
  | 0 => 0
  | i+1 => sprint i + max (-640) (16*((-6144-456*((i : Int)+1))/256))

theorem after_landing (p : Path x v t n) :
    x (t+28) - 4800 - 640*((n : Int)-t-37) ≤ x n := by
  have land (i : Nat) (h : i ≤ 9) :
      -6144-456*(i : Int) ≤ v (t+28+i) ∧ x (t+28) + sprint i ≤ x (t+28+i) := by
    induction i with
    | zero =>
      have := (p.fall (t+27) (by omega) (by omega)).2
      simp [sprint]; omega
    | succ i ih =>
      have := ih (by omega)
      have := p.land (t+28+i) (by omega) (by omega)
      rw [← Nat.add_assoc,sprint]
      omega
  have a := (land 9 (by decide)).2
  rw [show sprint 9 = -4800 by decide, show t+28+9 = t+37 by omega] at a
  have run (j : Nat) (lo : t+37 ≤ j) (hi : j ≤ n) :
      x (t+37) - 640*((j : Int)-t-37) ≤ x j := by
    induction lo with
    | refl => omega
    | @step i h ih =>
      rw [Nat.succ_eq_add_one]
      have := ih (by omega)
      have := p.run i h (by omega)
      omega
  have := run n p.duration (by omega)
  omega

theorem outgoing (p : Path x v t n) (j : Nat) (b : Int)
    (time : t ≤ j) (pos : 957*256 ≤ x j)
    (speed : b ≤ v j) (k : Nat) (endpt : j+k = t+28) :
    144*256 + retreat b k - 4800 < 640*((n : Int)-t-37) := by
  have drift (i : Nat) (h : j+i ≤ t+28) :
      b-416*(i : Int) ≤ v (j+i) ∧ x j + retreat b i ≤ x (j+i) := by
    induction i with
    | zero => simp [retreat,speed]
    | succ i ih =>
      have := ih (by omega)
      have := p.fall (j+i) (by omega) (by omega)
      have := p.air (j+i) (by omega) (by omega)
      rw [← Nat.add_assoc,retreat]
      omega
  have a := (drift k (by omega)).2
  rw [endpt] at a
  have := after_landing p
  have := p.pipe
  omega

theorem lower (p : Path x v t n) : 475 ≤ n := by
  by_cases h2815 : v t ≤ 2815
  · have a := incoming p 2815 10 (by decide) h2815 (by decide) (by decide)
    have z := outgoing p (t+11) (-2600) (by omega) p.clear (clearance p) 17 (by omega)
    rw [show ramp 2815 10 = 2832 by decide] at a
    rw [show retreat (-2600) 17 = -5760 by decide] at z
    omega
  by_cases h3600 : v t ≤ 3600
  · have a := incoming p 3600 8 (by decide) h3600 (by decide) (by decide)
    have z := outgoing p t (2816) (by omega) p.edge.2 (by omega) 28 (by omega)
    rw [show ramp 3600 8 = 2464 by decide] at a
    rw [show retreat (2816) 28 = -5152 by decide] at z
    omega
  by_cases h4000 : v t ≤ 4000
  · have a := incoming p 4000 7 (by decide) h4000 (by decide) (by decide)
    have z := outgoing p t (3601) (by omega) p.edge.2 (by omega) 28 (by omega)
    rw [show ramp 4000 7 = 2240 by decide] at a
    rw [show retreat (3601) 28 = -4112 by decide] at z
    omega
  by_cases h4800 : v t ≤ 4800
  · have a := incoming p 4800 5 (by decide) h4800 (by decide) (by decide)
    have z := outgoing p t (4001) (by omega) p.edge.2 (by omega) 28 (by omega)
    rw [show ramp 4800 5 = 1728 by decide] at a
    rw [show retreat (4001) 28 = -3504 by decide] at z
    omega
  by_cases h5300 : v t ≤ 5300
  · have a := incoming p 5300 4 (by decide) h5300 (by decide) (by decide)
    have z := outgoing p t (4801) (by omega) p.edge.2 (by omega) 28 (by omega)
    rw [show ramp 5300 4 = 1440 by decide] at a
    rw [show retreat (4801) 28 = -2272 by decide] at z
    omega
  have a := start p t (by have := p.room; omega) (by omega)
  have := p.edge
  have z := outgoing p t 5301 (by omega) p.edge.2 (by omega) 28 (by omega)
  rw [show retreat 5301 28 = -1488 by decide] at z
  omega

end Speedrun.Warps.Roof
#print axioms Speedrun.Warps.Roof.lower
