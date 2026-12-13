import Std
namespace Speedrun.Warps.Skid.Heights

/-- One bit per packed Y, starting at pixel 128. The feet must have
row offset at least five pixels and Y must be below pixel 207. -/

def band : Nat := 2^2816 - 1
def mask : Nat :=
  (band <<< 1280) ||| (band <<< 5376) ||| (band <<< 9472) |||
  (band <<< 13568) ||| ((2^2560-1) <<< 17664)

def clamp (w : Nat) := if 1024 ≤ w ∧ 128 ≤ w%256 then 1024 else w

/-- Force the argument to a numeral so the kernel can share suffixes. -/
def canon (f : Nat → Nat) (x : Nat) : Nat := Nat.casesOn x (f 0) (fun i ↦ f (i+1))

theorem canon_eq (f : Nat → Nat) (x : Nat) : canon f x = f x := by
  cases x <;> rfl

/-- Initial heights from which n further movements can all stay
inside the band. Each movement uses any one of the three rates. -/
def bits : Nat → Nat → Nat
  | 0, _ => mask
  | n+1, v =>
      let next := canon (bits n)
      mask &&& ((next (clamp (v+96)) ||| next (clamp (v+112)) ||| next (clamp (v+144))) >>> v)

def audit : Nat → Nat → Bool
  | 0, v => bits 9 v >>> 2581 == 0
  | h+1,v => audit h v && audit h (v + 2^h)

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
theorem checked : audit 12 0 = true := by decide +kernel

theorem checkedAt (ok : audit h base = true)
    (lo : base ≤ v) (hi : v < base + 2^h) : bits 9 v >>> 2581 = 0 := by
  induction h generalizing base with
  | zero =>
    have eq : v = base := by simp at hi; omega
    simpa [audit,eq] using ok
  | succ n ih =>
    simp only [audit,Bool.and_eq_true] at ok
    rw [Nat.pow_succ] at hi
    by_cases early : v < base + 2^n
    · exact ih ok.1 lo early
    exact ih ok.2 (by omega) (by omega)

theorem runBit (n i j : Nat) :
    (((2^n - 1 : Nat) <<< i).testBit j = true) ↔ (j ≥ i ∧ j-i < n) := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  simp

theorem inMask {y : Int} (low : 32768 ≤ y) (high : y < 207*256)
    (offset : 1280 ≤ y%4096) : mask.testBit (y-32768).toNat = true := by
  unfold mask band
  simp only [Nat.testBit_or, Bool.or_eq_true,runBit]
  omega

def Rate (g : Nat) := g = 96 ∨ g = 112 ∨ g = 144

theorem suffix {y v : Nat → Int} {g : Nat → Nat}
    (band : ∀ i ≤ 9, y i < 207*256 ∧ 1280 ≤ y i%4096)
    (down : ∀ i ≤ 9, 0 ≤ v i)
    (moves : ∀ i < 9, Rate (g i) ∧ y (i+1) = y i + v i ∧
      (v (i+1)).toNat = clamp ((v i).toNat + g i))
    (n i : Nat) (total : i+n = 9) (low : 32768 ≤ y i) :
    (bits n (v i).toNat).testBit (y i-32768).toNat = true := by
  have hit := inMask low (band i (by omega)).1 (band i (by omega)).2
  induction n generalizing i with
  | zero => exact hit
  | succ n ih =>
    obtain ⟨rate,add,next⟩ := moves i (by omega)
    have := down i (by omega)
    have tail := ih (i+1) (by omega) (by omega)
      (inMask (by omega) (band (i+1) (by omega)).1 (band (i+1) (by omega)).2)
    rw [next, show (y (i+1)-32768).toNat = (v i).toNat + (y i-32768).toNat by omega] at tail
    simp only [bits,canon_eq,Nat.testBit_and,hit,Bool.true_and,Nat.testBit_shiftRight,
      Nat.testBit_or,Bool.or_eq_true]
    rcases rate with eq | eq | eq <;> rw [eq] at tail
    · exact .inl (.inl tail)
    · exact .inl (.inr tail)
    · exact .inr tail

theorem upper {y v : Nat → Int} {g : Nat → Nat}
    (band : ∀ i ≤ 9, y i < 207*256 ∧ 1280 ≤ y i%4096)
    (down : ∀ i ≤ 9, 0 ≤ v i) (cap : v 0 ≤ 4095)
    (moves : ∀ i < 9, Rate (g i) ∧ y (i+1) = y i + v i ∧
      (v (i+1)).toNat = clamp ((v i).toNat + g i)) :
    y 0 ≤ 35348 := by
  apply Int.le_of_not_gt
  intro high
  have hit := suffix band down moves 9 0 rfl (by omega)
  have clear := checkedAt (v := (v 0).toNat) checked (by omega) (by change _ < 4096; omega)
  have test := congrArg (fun a : Nat ↦ a.testBit (y 0-35349).toNat) clear
  simp only [Nat.testBit_shiftRight,show 2581+(y 0-35349).toNat = (y 0-32768).toNat by omega,
    hit] at test
  simp at test

#print axioms checked
#print axioms upper
end Speedrun.Warps.Skid.Heights
