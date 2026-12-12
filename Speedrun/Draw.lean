import Std

namespace Speedrun.Warps.Draw

/-- Only the first two random bytes can affect either feedback
tap. Rotate right and feed their bit 1 XOR into the high end. -/
def shift (s : Nat) := s/2 + 32768 * ((s/512 + s/2) % 2)

def advance (s : Nat) : Nat → Nat
  | 0 => s
  | i+1 => advance (shift s) i

theorem add (s i j : Nat) : advance s (i+j) = advance (advance s i) j := by
  induction i generalizing s with
  | zero => simp [advance]
  | succ i ih => simp only [Nat.succ_add,advance,ih]

def draw (frame : Nat) := advance 0xa500 (frame-3-19) % 256

/-- Chunk the kernel calculation to bound reduction depth.
Every intermediate state is checked, including the final 329 steps. -/
private def verify (s : Nat) : List Nat → Bool
  | [] => decide (advance s 329 = 16582)
  | t::ts => decide (advance s 512 = t) && verify t ts

private theorem sound (s : Nat) (ts : List Nat) (ok : verify s ts = true) :
    advance s (512*ts.length+329) = 16582 := by
  induction ts generalizing s with
  | nil => exact of_decide_eq_true ok
  | cons t ts ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.length_cons,show 512*(ts.length+1)+329 = 512+(512*ts.length+329) by omega,
      add,ok.1]
    exact ih t ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem state : advance 0xa500 17737 = 16582 :=
  sound 0xa500
    [62665, 61792, 18411, 1250, 60912, 17948, 31489, 52863, 54819, 55184,
     7852, 33232, 53847, 24837, 27519, 8938, 9968, 22855, 34098,
     16295, 10009, 4222, 60565, 61651, 36567, 39838, 48759, 62798,
     29051, 34794, 53817, 43047, 49881, 15173] (by decide +kernel)

theorem first : draw 17759 = 198 := by
  unfold draw
  rw [show 17759-3-19 = 17737 by decide,state]

theorem delayed : draw 17760 = 99 := by
  unfold draw
  rw [show 17760-3-19 = 17737+1 by decide,add,state]
  decide

end Speedrun.Warps.Draw
#print axioms Speedrun.Warps.Draw.first
