import Speedrun.AccelModel

namespace Speedrun.Warps.Raised
open World11.Accel NES

/-- Packed speed, displacement in sixteenths and facing right.
An upper bound applies to both coordinates on the same path. -/
structure Bound where
  v : Int
  d : Int
  right : Bool

def gain (v : Int) (f g : Bool) :=
  if g then v + (if f then 228 else 456)
  else if !f && decide (6400 ≤ v) then v+456
  else max (v-152) (min 6399 (v + (if f then 208 else 416)))

def cap (v : Int) (f g last : Bool) :=
  let u := max 711 (gain v f g)
  if last then min u (max 6399 (v-152)) else u

theorem monotone (h : v ≤ w) (f g last : Bool) : cap v f g last ≤ cap w f g last := by
  cases f <;> cases g <;> cases last <;> simp [cap,gain] <;> (repeat' split) <;> omega

def right (s : State) := decide (s.face = 1)

/-- A final grounded Down input masks horizontal control. A landing
from the air can retain direction at walking speed. -/
def Finish (s t : State) (m : Fin 4) :=
  (t.air = false ∧ m.val = 0) ∨ (t.air = true ∧ s.v < 6400)

private theorem adders (r : Rule 22 s t m u a p) (fast : 256 ≤ s.v) :
    a ≤ (if right s then 228 else 456) ∧
    (p = .walk → a ≤ (if right s then 208 else 416)) := by
  have eq := r.adder
  rw [r.direction fast] at eq
  simp only [right,decide_eq_true_eq]
  grind

private theorem bounded (r : Rule 22 s t m u a p) :
    t.v ≤ max 711 (gain s.v (right s) (right t)) := by
  have h := r.gain.1
  have reset := r.reset
  by_cases fast : 256 ≤ s.v
  · obtain ⟨large,small⟩ := adders r fast
    have dir := r.direction fast
    have face := r.facing
    have run := r.run
    unfold gain
    split
    · omega
    next other =>
      have ot : t.face ≠ 1 := by simpa [right] using other
      split
      · have := r.size
        omega
      next low =>
        have walk : p = .walk := by
          rcases r.pace with runMode | walk
          · specialize run runMode
            simp [right] at low
            split at run <;> simp_all <;> grind
          · exact walk
        specialize small walk
        rcases r.friction with c | ⟨air,_,eq⟩
        · by_cases odd : m.val % 2 = 1
          · have := c.walk walk odd
            omega
          have := r.size
          have even : m.val % 2 = 0 := by omega
          by_cases positive : 256 ≤ u
          · have := c.brake positive even
            omega
          omega
        have smallV : s.v < 6400 := by
          simp [right] at low
          simp [air] at face
          grind
        omega
  · have := r.size
    omega

theorem speed (r : Rule 22 s t m u a p) (exit : last = true → Finish s t m) :
    t.v ≤ cap s.v (right s) (right t) last := by
  have base := bounded r
  unfold cap
  split
  · rename_i yes
    refine Int.le_min.mpr ⟨base,?_⟩
    have h := r.gain.1
    have reset := r.reset
    have := r.size
    by_cases slow : s.v < 256
    · omega
    rcases exit yes with ⟨ground,zero⟩ | ⟨air,low⟩
    · rcases r.friction with c | ⟨air,_,_⟩
      · by_cases pos : 256 ≤ u
        · have b := c.brake pos (by simp [zero])
          omega
        omega
      grind
    · have walk : p = .walk := by
        rcases r.pace with run | walk
        · have := r.run run
          simp [air] at this
          omega
        exact walk
      rcases r.friction with c | ⟨_,_,eq⟩
      · by_cases odd : m.val % 2 = 1
        · have := c.walk walk odd
          omega
        by_cases positive : 256 ≤ u
        · have := c.brake positive (by omega)
          omega
        omega
      omega
  exact base

/-- A certificate of simultaneous upper bounds after each update.
By move 14, the fastest speed and the largest displacement
require different histories. -/
def frontier : Nat → List Bound
  | 0 => [⟨1543,0,false⟩,⟨1583,0,true⟩,⟨255,64,false⟩,⟨255,64,true⟩]
  | 1 => [⟨1959,7,false⟩,⟨1999,7,true⟩,⟨711,66,false⟩,⟨711,66,true⟩]
  | 2 => [⟨2375,16,false⟩,⟨2415,16,true⟩,⟨1127,70,false⟩,⟨1167,70,true⟩]
  | 3 => [⟨2791,26,false⟩,⟨2831,27,true⟩,⟨1543,76,false⟩,⟨1583,76,true⟩]
  | 4 => [⟨3207,38,false⟩,⟨3247,38,true⟩,⟨1959,83,false⟩,⟨1999,83,true⟩]
  | 5 => [⟨3623,52,false⟩,⟨3663,52,true⟩,⟨2375,92,false⟩,⟨2415,92,true⟩]
  | 6 => [⟨4039,67,false⟩,⟨4079,67,true⟩,⟨2791,102,false⟩,⟨2831,103,true⟩]
  | 7 => [⟨4455,84,false⟩,⟨4495,84,true⟩,⟨3207,114,false⟩,⟨3247,114,true⟩]
  | 8 => [⟨4871,103,false⟩,⟨4911,103,true⟩,⟨3623,128,false⟩,⟨3663,128,true⟩]
  | 9 => [⟨5287,123,false⟩,⟨5327,123,true⟩,⟨4039,143,false⟩,⟨4079,143,true⟩]
  | 10 => [⟨5703,145,false⟩,⟨5743,145,true⟩,⟨4455,160,false⟩,⟨4495,160,true⟩]
  | 11 => [⟨6119,168,false⟩,⟨6159,169,true⟩,⟨4871,179,false⟩,⟨4911,179,true⟩]
  | 12 => [⟨6399,192,false⟩,⟨6575,193,true⟩,⟨6367,193,false⟩,⟨5287,199,false⟩,⟨5327,199,true⟩]
  | 13 => [⟨6855,218,true⟩,⟨6423,218,false⟩,⟨6823,219,true⟩,⟨5703,221,false⟩,⟨5743,221,true⟩]
  | 14 => [⟨7083,245,true⟩,⟨6879,244,false⟩,⟨6671,245,false⟩,⟨7051,246,true⟩]
  | 15 => [⟨6931,272,false⟩,⟨6931,272,true⟩]
  | _ => []

def covers (b : Bound) (v d : Int) (f : Bool) : Bool :=
  b.right == f && decide (v ≤ b.v) && decide (d ≤ b.d)

def last (i : Nat) := decide (i = 14)

def advances (i : Nat) (b : Bound) (g : Bool) : Bool :=
  let w := cap b.v b.right g (last i)
  (frontier (i+1)).any fun z => covers z w (b.d + max 0 (w/256)) g

private theorem checked :
    ∀ i : Fin 16, (frontier i.val).all (fun b =>
      decide (b.d ≤ 272) &&
      (decide (i.val = 15) || (advances i.val b false && advances i.val b true))) = true := by
  decide +kernel

/-- Running on the last move can add 40 extra units, but leaves
Mario facing right, which reduces the next acceleration. -/
def releaseLimit (f : Bool) : Int := if f then 1583 else 1543

/-- At the fifth update, either stay left of the side probe
or allow up to four extra pixels after another speed reset. -/
def Start (s : State) :=
  (s.x < 2419*256 ∧ s.v ≤ releaseLimit (right s)) ∨ (s.x < 2423*256 ∧ s.v ≤ 255)

/-- Two blocked moves leave at most the residual fraction. Even
granting full running acceleration on release, the next two
airborne moves have only walking friction at low speed. -/
private theorem air_gain (r : Rule 22 s t m u a p) (air : t.air = true) (slow : s.v < 6400) :
    t.v ≤ max 0 s.v + 416 := by
  have := r.gain.1
  have reset := r.reset
  have size := r.size
  rcases r.pace with run | walk
  · have high := r.run run
    simp [air] at high
    omega
  have ad := r.adder
  simp [walk] at ad
  grind

theorem release (first : Rule 22 a b m u d p) (second : Rule 22 b c m' u' d' p')
    (third : Rule 22 c z m'' u'' d'' p'') (blocked : a.v ≤ 255)
    (air : c.air = true) (rise : z.air = true) (clear : z.x < 2419*256) : Start z := by
  have := first.gain.1
  have := first.reset
  have := first.size
  have := air_gain second air (by omega)
  have := air_gain third rise (by omega)
  exact .inl ⟨clear, by unfold releaseLimit; split <;> omega⟩

def Step (i : Nat) (s t : State) :=
  t.v ≤ cap s.v (right s) (right t) (last i) ∧
  t.x - s.x ≤ max 0 (16*(cap s.v (right s) (right t) (last i)/256))

theorem of_rule (r : Rule 22 s t m u a p) (exit : i = 14 → Finish s t m) :
    Step i s t :=
  by
    have v := speed (last := last i) r (by simpa [last] using exit)
    exact ⟨v,by have := r.position; omega⟩

theorem reach (p : Nat → State) (start : Start (p 0))
    (steps : ∀ i < n, Step i (p i) (p (i+1))) (limit : n ≤ 15) :
    ∃ b ∈ frontier n, b.right = right (p n) ∧ (p n).v ≤ b.v ∧
      (p n).x < 2419*256 + 16*b.d := by
  induction n with
  | zero =>
    rcases start with ⟨pos,v⟩|⟨pos,v⟩
    · exact ⟨⟨releaseLimit (right (p 0)),0,right (p 0)⟩,
        by cases right (p 0) <;> simp [frontier,releaseLimit],rfl,v,by dsimp; omega⟩
    · exact ⟨⟨255,64,right (p 0)⟩,by cases right (p 0) <;> simp [frontier],rfl,v,by dsimp; omega⟩
  | succ i ih =>
    obtain ⟨b,mem,f,v,d⟩ := ih (fun k lt => steps k (by omega)) (by omega)
    have ok := List.all_eq_true.mp (checked ⟨i,by omega⟩) b mem
    simp [show i ≠ 15 by omega] at ok
    have adv : advances i b (right (p (i+1))) = true := by
      cases right (p (i+1)) <;> simp_all
    obtain ⟨z,hz,c⟩ := List.any_eq_true.mp adv
    simp [covers] at c
    obtain ⟨a,dx⟩ := steps i (by omega)
    rw [← f] at a dx
    have le := monotone v b.right (right (p (i+1))) (last i)
    exact ⟨z,hz,c.1.1,by omega,by omega⟩

theorem bound (p : Nat → State) (start : Start (p 0))
    (steps : ∀ i < n, Step i (p i) (p (i+1))) (limit : n ≤ 15) :
    (p n).x < 2436*256 := by
  obtain ⟨b,mem,_,_,d⟩ := reach p start steps limit
  have ok := List.all_eq_true.mp (checked ⟨n,by omega⟩) b mem
  simp at ok
  omega

end Speedrun.Warps.Raised

#print axioms Speedrun.Warps.Raised.release
#print axioms Speedrun.Warps.Raised.of_rule
#print axioms Speedrun.Warps.Raised.bound
