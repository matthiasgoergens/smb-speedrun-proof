import Speedrun.Buffer
import Speedrun.Mouth

namespace Speedrun.Warps.Mouth
open Selector

def pixel (s : CPU) := 256*(s.ram 0x6d).toNat + (s.ram 0x86).toNat

def prefixRun (rom : ROM) (s : CPU) (test : Byte → Bool → Bool) :=
  execute rom (.before 0xe404) (fun t => test t.a t.carry) 20 0xe3e8 s 0 []

def high (s : CPU) (d : Byte) :=
  (arithmetic (s.ram 0x6d) 0 true (arithmetic d (s.ram 0x86) true false).2).1

def prediction (s : CPU) (d : Byte) (test : Byte → Bool → Bool) :=
  let v := mask (high s d) 1
  test ((v >>> 1) ||| (arithmetic d (s.ram 0x86) true false).1) (v.getLsbD 0)

/-- Start at INY with either the head index or the left foot
index for one of the three size and stance choices. -/
def Front (rom : ROM) :=
  ∀ s test (i : Fin 3) (right : Bool),
    prefixRun rom {s with y := BitVec.ofNat 8 (7*i.val + right.toNat)} test =
      prediction s (if right then 12 else 3) test

def address (col : Nat) : Byte :=
  BitVec.ofNat 8 (if col < 16 then col else 208 + col%16)

def rotated (a : Byte) (carry : Bool) : Byte :=
  BitVec.ofNat 8 (a.toNat/2 + 128*carry.toNat)

theorem index (s : CPU) (d : Byte) :
    let a := (arithmetic d (s.ram 0x86) true false).1
    let v := mask (high s d) 1
    (rotated a (v.getLsbD 0)).toNat/8 = (pixel s + d.toNat)/16%32 := by
  have parity (b : Byte) : ((mask b 1).getLsbD 0).toNat = b.toNat%2 := by
    revert b
    unfold mask
    decide +kernel
  dsimp only [rotated]
  rw [parity]
  simp only [high,pixel,arithmetic,↓reduceIte,show false.toNat = 0 from rfl,show (0:Byte).toNat = 0 from rfl,BitVec.toNat_ofNat]
  by_cases h : 256 ≤ d.toNat + (s.ram 134).toNat <;> simp [h] <;> omega

def probe (rom : ROM) (s : CPU) (test : Byte → Byte → Bool) :=
  execute rom (.before 0xe404) (fun t => Buffer.probe rom t 0 0 test) 20 0xe3e8 s 0 []

theorem foot (front : Front rom) (back : Buffer.Code rom) (s : CPU)
    (test : Byte → Byte → Bool) (i : Fin 3) (right : Bool) :
    probe rom {s with y := BitVec.ofNat 8 (7*i.val + right.toNat)} test =
    test (address ((pixel s + (if right then 12 else 3))/16%32)) 5 := by
  have col (a : Byte) : Buffer.column a = address (a.toNat/8) := by
    revert a
    decide +kernel
  have bit (a : Byte) : mask a 1 >>> 1 = 0 := by
    revert a
    unfold mask
    decide +kernel
  unfold probe
  unfold Buffer.Code at back
  simp only [back]
  change prefixRun rom _ (fun a b => test (Buffer.column (rotated a b)) 5) = _
  rw [front]
  have z (a : Byte) : 0 ||| a = a := by revert a; decide +kernel
  simp only [prediction,bit,z,col,index]
  cases right <;> rfl


/-- Reaching the first setup instruction means all three tests passed. -/
def accepts (rom : ROM) (s : CPU) :=
  run rom (.before 0xdefa) (fun _ => true) 12 0xdee8 s

def TestCode (rom : ROM) := ∀ s, accepts rom s =
  choose (equal (mask (s.ram 0x0b) 4) 0) false
    (choose (inv (equal (s.ram 0) 17)) false
      (choose (inv (equal (s.ram 1) 16)) false true))

theorem pair (code : TestCode rom) (s : CPU) :
    accepts rom s = true ↔ mask (s.ram 0x0b) 4 ≠ 0 ∧
      s.ram 0 = 17 ∧ s.ram 1 = 16 := by
  rw [code]
  simp only [choose,equal,inv,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne]
  grind


/-- Combine the two address calculations with the pipe branch.
The two probes sample a shared row, and the caller passes those
bytes intact in $01 and $00. The row may contain stale tiles. -/
theorem sampled (front : Front rom) (back : Buffer.Code rom) (code : TestCode rom)
    (s slots : CPU) (i : Fin 3) (read : Byte → Byte → Byte)
    (clean : ∀ j < 32, read (address j) 5 = 16 → j ∈ columns.map (·%32))
    (samples : ∀ right : Bool,
      probe rom {s with y := BitVec.ofNat 8 (7*i.val + right.toNat)}
        (fun lo hi => read lo hi == slots.ram (if right then 0 else 1)) = true)
    (success : accepts rom slots = true) : Feet columns (pixel s) := by
  obtain ⟨_,r,l⟩ := (pair code slots).mp success
  have a := samples false
  have b := samples true
  rw [foot front back] at a b
  simp only [Bool.false_eq_true,↓reduceIte,beq_iff_eq,l,r] at a b
  refine ⟨fun j => if j < 32 then (read (address j) 5).toNat else 0,?_,?_,?_⟩
  · intro j hj
    dsimp only at hj
    split at hj
    · exact clean j (by omega) (BitVec.eq_of_toNat_eq hj)
    · contradiction
  · simp only [Nat.mod_lt _ (by decide : 0 < 32),↓reduceIte,a]
    rfl
  · simp only [Nat.mod_lt _ (by decide : 0 < 32),↓reduceIte,b]
    rfl

end Speedrun.Warps.Mouth
#print axioms Speedrun.Warps.Mouth.foot
#print axioms Speedrun.Warps.Mouth.sampled
