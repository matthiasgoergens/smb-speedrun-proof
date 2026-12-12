import Std

namespace Speedrun.Warps.FishLife

/-- Positions and downward speeds in 1/256 pixels. Count only
gravity updates that leave the fish short of vertical page 2. -/
structure Step (y v z w : Nat) : Prop where
  move : z = y+v
  inside : z < 512*256
  cap : 1024 ≤ v → 1024 ≤ w
  low : v < 1024 → v+13 ≤ w ∨
    (1 ≤ (z/256)%256 ∧ (z/256)%256 ≤ 15 ∧ 227 ≤ v%256 ∧ w = v+29-256)
  high : v < 1024 → w ≤ v+29

/-- Byte arithmetic of the downward update. The second addition
affects only the fraction. Only target 15 matters for a wrap. -/
def gravity (v : Nat) :=
  if v+13 ≥ 1280 ∧ (v+13)%256 ≥ 128 then 1280 else v+13

def adjust (target : Nat → Nat) (z a : Nat) :=
  let delta := (z/256 + 384 - target (a%256/16))%256
  if 121 ≤ delta ∧ delta ≤ 135 then a/256*256 + (a+16)%256 else a

theorem downward (target : Nat → Nat) (last : target 15 = 8)
    (inside : y+v < 512*256) :
    Step y v (y+v) (adjust target (y+v) (gravity v)) := by
  refine ⟨rfl, inside, ?_, ?_, ?_⟩
  · intro fast
    unfold adjust gravity
    dsimp
    split <;> split <;> omega
  · intro slow
    rw [show gravity v = v+13 by unfold gravity; split <;> omega]
    unfold adjust
    dsimp
    split
    · by_cases high : 240 ≤ (v+13)%256
      · rw [show (v+13)%256/16 = 15 by omega, last] at *
        right
        omega
      · left
        omega
    · exact .inl (by omega)
  · intro slow
    rw [show gravity v = v+13 by unfold gravity; split <;> omega]
    unfold adjust
    dsimp
    split <;> omega

#print axioms downward

inductive Live : Nat → Nat → Nat → Prop where
  | stop (inside : y < 512*256) : Live y v 0
  | tick (step : Step y v z w) (rest : Live z w n) : Live y v (n+1)

private def bonus (v : Nat) :=
  if 1024 ≤ v then 1075369 else 1075369 - (1037-v)*(1037-v)

private theorem gain (v w : Nat) (fast : 1024 ≤ v → 1024 ≤ w)
    (up : v < 1024 → v+13 ≤ w) : 26624 + bonus v ≤ 26*v + bonus w := by
  unfold bonus
  split
  · rw [ite_eq_left (fast (by omega))]
    omega
  next h =>
    have := up (by omega)
    have le := Nat.mul_le_mul (show 1037-v ≤ 1037 by omega) (show 1037-v ≤ 1037 by omega)
    have lin : 26624 ≤ 26*v + (1037-v)*(1037-v) - (1024-v)*(1024-v) := by
      rw [show 1037-v = 1024-v+13 by omega,Nat.add_mul,Nat.mul_add,Nat.mul_add]
      omega
    have mono := Nat.mul_le_mul (show 1037-w ≤ 1024-v by omega) (show 1037-w ≤ 1024-v by omega)
    split <;> omega

private def Safe (y v : Nat) := 1024 ≤ v ∨ 26*y ≤ 26*(94*256) + v*v

private def Clear (y v : Nat) := 272*256 ≤ y ∨ (16*256 ≤ y ∧ Safe y v)

private theorem clean (step : Step y v z w) (ok : Clear y v) :
    Clear z w ∧ 26624 + 26*y + bonus v ≤ 26*z + bonus w := by
  obtain ⟨move,inside,cap,low,_⟩ := step
  unfold Clear Safe at *
  have up (lt : v < 1024) : v+13 ≤ w := by
    have := Nat.mul_le_mul (show v ≤ 1023 by omega) (show v ≤ 1023 by omega)
    specialize low lt
    omega
  have := gain v w cap up
  refine ⟨?_,by omega⟩
  by_cases slow : v < 1024
  · have le := Nat.mul_le_mul (up slow) (up slow)
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at le
    omega
  specialize cap (by omega)
  omega

private theorem tail (path : Live y v n) (ok : Clear y v) :
    26624*n + 26*y + bonus v ≤ 26*(512*256-1) + 1075369 := by
  induction path with
  | stop inside => unfold bonus; split <;> omega
  | tick step _ ih =>
    obtain ⟨next,inc⟩ := clean step ok
    specialize ih next
    omega

/-- The extra 16 added to the low byte can wrap. Even in that
case the displacement and this bounded term gain 64 per step. -/
private def boost (v : Nat) := 5*min v 64 - 4*min (v-180) 47

private theorem progress (step : Step y v z w) :
    y + boost v + 64 ≤ z + boost w := by
  obtain ⟨move,inside,cap,low,high⟩ := step
  unfold boost
  by_cases slow : v < 1024
  · specialize low slow
    specialize high slow
    have : v%256 ≤ v := Nat.mod_le _ _
    omega
  omega

/-- From either 16-pixel band, spend at most 69 ticks reaching
clear water, then use the acceleration bound. -/
private theorem band (path : Live y v n) (start : base ≤ y) (below : y < base+4096)
    (which : base = 0 ∨ base = 256*256) :
    64*n + y + boost v ≤ base + 4095 + 320 + 64*(1 + (if base = 0 then 165 else 101)) := by
  induction path with
  | @stop y v inside =>
    have : boost v ≤ 320 := by unfold boost; omega
    omega
  | @tick y v z w n step rest ih =>
    have inc := progress step
    by_cases small : z < base+4096
    · specialize ih (by have := step.move; omega) small
      omega
    have ok : Clear z w := by
      unfold Clear Safe
      have := step.move
      have := step.cap
      omega
    have finish := tail rest ok
    have : boost v ≤ 320 := by unfold boost; omega
    split <;> omega

private theorem second (path : Live y v n) (start : 256*256 ≤ y) : n ≤ 170 := by
  by_cases high : 272*256 ≤ y
  · have := tail path (.inl high)
    omega
  have := band path start (by omega) (.inr rfl)
  simp only [show ¬ (256*256 : Nat) = 0 by decide,↓reduceIte] at this
  omega

private theorem falling (step : Step y v z w) (fast : 256 ≤ v) : 256 ≤ w := by
  obtain ⟨_,_,cap,low,_⟩ := step
  by_cases small : v < 1024
  · specialize low small
    omega
  exact Nat.le_trans (by decide) (cap (by omega))

private theorem quick (path : Live y v n) (start : 256*256 ≤ y)
    (fast : 256 ≤ v) : 256*n + min y (272*256) ≤ 256*101 + 272*256 := by
  induction path with
  | stop => omega
  | @tick y v z w n step rest ih =>
    have := step.move
    by_cases high : 272*256 ≤ y
    · have bound := tail (.tick step rest) (.inl high)
      omega
    specialize ih (by omega) (falling step fast)
    by_cases passed : 272*256 ≤ y+256
    · have bound := tail rest (.inl (by omega))
      omega
    omega

private theorem middle (path : Live y v n) (start : 94*256 ≤ y) (below : y < 256*256) :
    26624*n + 26*y + bonus v ≤ 26*(256*256-1) + 1075369 + 26624*118 ∨
      (v < 256 ∧ 13*n + v ≤ 13*171+255) := by
  induction path with
  | stop inside => left; unfold bonus; split <;> omega
  | @tick y v z w n step rest ih =>
    have move := step.move
    by_cases low : z < 256*256
    · specialize ih (by omega) low
      have inc := gain v w step.cap (fun lt => by have := step.low lt; omega)
      have up : v < 1024 → v+13 ≤ w := fun lt => by have := step.low lt; omega
      have := falling step
      omega
    by_cases fast : 256 ≤ w
    · have := quick rest (by omega) fast
      left
      unfold bonus
      split <;> omega
    have := second rest (by omega)
    have := falling step
    omega

theorem lifetime (path : Live y v n) : n ≤ 234 := by
  by_cases low : y < 4096
  · have := band path (Nat.zero_le y) low (.inl rfl)
    simp at this
    omega
  by_cases safe : y ≤ 94*256
  · have := tail path (.inr ⟨by omega,.inr (by omega)⟩)
    omega
  by_cases high : 256*256 ≤ y
  · have := second path high
    omega
  have := middle path (by omega) (by omega)
  omega

#print axioms lifetime

end Speedrun.Warps.FishLife
