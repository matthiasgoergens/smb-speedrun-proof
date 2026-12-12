import Std

namespace Speedrun.World11.Jump

/-- NTSC non-swimming jump tables after merging duplicate rows.
Positive displacement points down, in units of 1/256 pixel. -/
inductive Class where
  | slow | medium | fast
  deriving DecidableEq

def launch : Class → Int
  | .slow | .medium => -1024
  | .fast => -1280

def gravity (c : Class) (tick : Nat) : Int :=
  match c with
  | .slow => if tick = 0 then 32 else 112
  | .medium => if tick = 0 then 30 else 96
  | .fast => if tick = 0 then 40 else 144

/-- The first horizontal call is airborne already. The gravity addition
takes effect only after adding the current velocity to the position. -/
def envelope (c : Class) : Nat → Int × Int
  | 0 => (0, launch c)
  | n+1 =>
    let (y, v) := envelope c n
    (y + v, v + gravity c n)

private theorem clears (c : Class) :
    (List.range 20).all (fun k => decide ((envelope c (k+1)).1 < 0)) = true := by
  cases c <;> decide

/-- Tapping or holding A may vary the acceleration. Any downward speed
clipping also respects the inequality. The landing surface must be at
the launch height or lower. Excludes head impacts and external impulses. -/
theorem landing (c : Class) (y v : Nat → Int) (n : Nat)
    (start : y 0 = 0) (speed : v 0 = launch c)
    (air : ∀ k < n, y (k+1) ≤ y k + v k ∧ v (k+1) ≤ v k + gravity c k)
    (later : 0 < n) (floor : 0 ≤ y n) : 21 ≤ n := by
  have bound : y n ≤ (envelope c n).1 ∧ v n ≤ (envelope c n).2 := by
    clear later floor
    induction n with
    | zero => simp [envelope, start, speed]
    | succ k ih =>
      obtain ⟨py, pv⟩ := ih fun i hi => air i (by omega)
      obtain ⟨dy, dv⟩ := air k (by omega)
      simp only [envelope]
      omega
  cases n with
  | zero => omega
  | succ k =>
    by_cases h : k < 20
    · have neg := of_decide_eq_true (List.all_eq_true.mp (clears c) k (List.mem_range.mpr h))
      omega
    · omega

end Speedrun.World11.Jump

#print axioms Speedrun.World11.Jump.landing
