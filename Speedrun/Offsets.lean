import Speedrun.Turn

namespace Speedrun.Warps.Offsets

/-- A window of updates bounded by high bytes of packed speeds.
Index zero denotes the first movement in the window. -/
def Window (x : Nat → Int) (a k : Nat) (limit : Nat → Int) :=
  ∀ i < k, x (a+i+1) - x (a+i) ≤ min 640 (16*(limit i / 256))

def deficit (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => deficit f i + (640 - min 640 (16*(f i / 256)))

def lost (x : Nat → Int) (t : Nat) := 640*(t : Int) - x t

theorem charge (h : Window x a k f) :
    lost x a + deficit f k ≤ lost x (a+k) := by
  induction k with
  | zero => simp [deficit]
  | succ k ih =>
    have := ih (fun i hi => h i (by omega))
    have := h k (by omega)
    rw [← Nat.add_assoc,deficit]
    unfold lost at *
    omega

/-- First move at 304, then 152 per falling tick. After landing
give away doubled running friction immediately. -/
def drop (i : Nat) : Int :=
  152 + 152*min ((i : Int)+1) 34 + 456*max 0 ((i : Int)-33)

def recover (i : Nat) : Int := 255 + 456*((i : Int)+1)

def stop (i : Nat) : Int := 4095 + 456*(5-(i : Int))

/-- Either one prolonged displacement inside the blocks or two
separated side collisions. The start and location are unrestricted
apart from non-overlap with the other charged windows. -/
inductive Build (x : Nat → Int) (endTick : Nat) : Prop where
  | drift (a : Nat) (first : 50 ≤ a) (last : a+40 ≤ endTick)
      (slow : x (a+19) - x a ≤ 17*256)
      (reset : Window x (a+19) 21 recover)
  | twice (a b : Nat) (first : 50 ≤ a) (sep : a+23 ≤ b) (last : b+23 ≤ endTick)
      (hit : x (a+2) - x a ≤ 640) (hit' : x (b+2) - x b ≤ 640)
      (reset : Window x (a+2) 21 recover)
      (reset' : Window x (b+2) 21 recover)

structure Main (x : Nat → Int) (n : Nat) : Prop where
  start : x 0 ≤ 40*256
  opening : Window x 0 50 drop
  cap : ∀ i < n, x (i+1) ≤ x i + 640
  room : 56 ≤ n
  offset : Build x (n-6)
  brake : Window x (n-6) 6 stop
  pipe : 1348*256 ≤ x n

theorem mono (m : Main x n) (h : a ≤ b) (hi : b ≤ n) :
    lost x a ≤ lost x b := by
  induction h with
  | refl => omega
  | @step j _ ih =>
    have := ih (by omega)
    have := m.cap j hi
    rw [Nat.succ_eq_add_one]
    unfold lost at *
    omega

theorem offset_cost (m : Main x n) : lost x 50 + 14496 ≤ lost x (n-6) := by
  have price : deficit recover 21 = 6688 := by decide
  cases m.offset with
  | drift a first last slow reset =>
    have := mono m first (by omega)
    have := mono m last (by omega)
    have h := charge reset
    rw [price,show a+19+21 = a+40 by omega] at h
    unfold lost at *
    omega
  | twice a b first sep last hit hit' reset reset' =>
    have := mono m first (by omega)
    have := mono m sep (by omega)
    have := mono m last (by omega)
    have h := charge reset
    have g := charge reset'
    rw [price,show a+2+21 = a+23 by omega] at h
    rw [price,show b+2+21 = b+23 by omega] at g
    unfold lost at *
    omega

theorem lower (m : Main x n) : 577 ≤ n := by
  have a := charge m.opening
  have b := offset_cost m
  have c := charge m.brake
  have := m.room
  rw [show deficit drop 50 = 17632 by decide, Nat.zero_add] at a
  rw [show deficit stop 6 = 1936 by decide, show n-6+6 = n by omega] at c
  have := m.start
  have := m.pipe
  unfold lost at *
  omega

end Speedrun.Warps.Offsets
#print axioms Speedrun.Warps.Offsets.lower
