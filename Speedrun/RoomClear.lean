import Speedrun.Selector

namespace Speedrun.Warps.RoomClear
open Speedrun.Selector

/-- Decode the fixed loop at $90CC. Check every instruction, including
the four signed branch displacements. The caller supplies Y. -/
def loop (r : ROM) : Bool :=
  let op := fun pc code arg => r pc == code && r (pc+1) == arg
  op 0x90cc 0xa2 7 && op 0x90ce 0xa9 0 && op 0x90d0 0x85 6 &&
  op 0x90d2 0x86 7 && op 0x90d4 0xe0 1 && op 0x90d6 0xd0 4 &&
  op 0x90d8 0xc0 96 && op 0x90da 0xb0 2 && op 0x90dc 0x91 6 &&
  r 0x90de == 0x88 && op 0x90df 0xc0 255 && op 0x90e1 0xd0 (256-15) &&
  r 0x90e3 == 0xca && op 0x90e4 0x10 (256-20) && r 0x90e6 == 0x60

def put (m : RAM) (a : Nat) (v : Byte) : RAM := fun j => if j = a then v else m j

/-- One CPX/CPY and conditional STA ($06),Y. Re-read the pointer
each time because the loop writes through zero page itself. -/
def step (x y : Nat) (m : RAM) :=
  if x = 1 ∧ 96 ≤ y then m
  else put m (((m 6).toNat + 256*(m 7).toNat + y)%65536) 0

/-- The counter is Y+1. DEY from zero terminates at $FF. -/
def sweep (x : Nat) : Nat → RAM → RAM
  | 0, m => m
  | y+1, m => sweep x y (step x y m)

/-- The outer counter is X+1. Each STX changes the pointer high byte. -/
def pages : Nat → Nat → RAM → RAM
  | 0, _, m => m
  | x+1, n, m => pages x 256 (sweep x n (put m 7 (BitVec.ofNat 8 x)))

def clear (m : RAM) := pages 8 76 (put m 6 0)

def block (x n : Nat) (m : RAM) : RAM := fun j =>
  if 256*x ≤ j ∧ j < 256*x+n ∧ ¬(x = 1 ∧ 352 ≤ j) then 0 else m j

theorem sweep_eq (x n : Nat) (m : RAM) (hx : x < 8) (hn : n ≤ 256)
    (lo : m 6 = 0) (hi : (m 7).toNat = x) : sweep x n m = block x n m := by
  induction n generalizing m with
  | zero =>
    funext j
    simp [sweep, block]
    omega
  | succ y ih =>
    have small : 256*x+y < 65536 := by omega
    have st : step x y m =
        if x = 1 ∧ 96 ≤ y then m else put m (256*x+y) 0 := by
      simp [step,lo,hi,Nat.mod_eq_of_lt small]
    rw [sweep, ih _ (by omega)]
    · funext j
      rw [st]
      simp only [block]
      grind [put]
    · rw [st]
      grind [put]
    · rw [st]
      split
      · exact hi
      · unfold put
        split
        · simp
          omega
        · exact hi

theorem page_eq (x n : Nat) (m : RAM) (hx : x < 8) (hn : n ≤ 256) (lo : m 6 = 0) :
    pages (x+1) n m = pages x 256 (block x n (put m 7 (BitVec.ofNat 8 x))) := by
  rw [pages, sweep_eq x n _ hx hn]
  · simp [put,lo]
  · simp [put,Nat.mod_eq_of_lt (show x < 256 by omega)]

def fast : Nat → Nat → RAM → RAM
  | 0, _, m => m
  | x+1, n, m => fast x 256 (block x n (put m 7 (BitVec.ofNat 8 x)))

theorem fast_eq (k n : Nat) (m : RAM) (hk : k ≤ 8) (hn : n ≤ 256) (lo : m 6 = 0) :
    pages k n m = fast k n m := by
  induction k generalizing n m with
  | zero => rfl
  | succ x ih =>
    rw [page_eq x n m hk hn lo,fast]
    apply ih _ _ (by omega) (by decide)
    simp [block,put,lo]

theorem cleared (m : RAM) (j : Nat) :
    clear m j = if j < 0x160 ∨ 0x200 ≤ j ∧ j < 0x74c then 0 else m j := by
  unfold clear
  rw [fast_eq _ _ _ (by decide) (by decide) (by rfl)]
  simp only [fast,block,put]
  grind

end Speedrun.Warps.RoomClear
#print axioms Speedrun.Warps.RoomClear.cleared
