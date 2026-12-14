import Speedrun.CastleRender

namespace Speedrun.Warps.CastleRender
open Selector WorldWrites

/-- Project the object classifier from the first AND at $95A5
until $9616. A and X start with the first byte and 16 respectively.
Only the low nibble of A survives the first instruction. Reads
through ($E7),Y here all use the second byte. At LDX $08 the
slot index is immaterial to the rest of the classification.
Return 256 for a skipped record and none on unsupported execution. -/
def decode (r : ROM) (second : Nat) : Nat → Nat → Nat → Nat → Nat → Nat →
    Bool → Bool → Option Nat
  | 0, _, _, _, _, _, _, _ => none
  | f+1, pc, a, x, z, group, zero, carry =>
    let arg := r (pc+1)
    let addr := arg + 256*r (pc+2)
    let step := decode r second f
    let go := fun p ↦ step p a x z group zero carry
    let branch := fun b ↦ go (if b = true then (pc+2+((arg+128)%256))-128 else pc+2)
    let read := fun b ↦ step (pc+2) b x z group (b == 0) carry
    if pc = 0x9616 then some ((a+group)%256)
    else match r pc with
    | 0xa2 => step (pc+2) a arg z group (arg == 0) carry
    | 0x86 => if arg = 7 then step (pc+2) a x z x zero carry else none
    | 0xa6 => if arg = 8 then step (pc+2) a 0 z group true carry else none
    | 0x29 => read (a &&& arg)
    | 0xc9 => step (pc+2) a x z group (a == arg) (decide (a ≥ arg))
    | 0xd0 => branch (!zero)
    | 0xf0 => branch zero
    | 0xb0 => branch carry
    | 0xa9 => read arg
    | 0x85 => if arg = 7 then step (pc+2) a x z a zero carry
              else if arg = 0 then step (pc+2) a x a group zero carry else none
    | 0xa5 => if arg = 0 then read z else none
    | 0xc8 => go (pc+1)
    | 0xb1 => if arg = 0xe7 then read second else none
    | 0xee => if addr = 0x745 then go (pc+3) else none
    | 0x4c => go addr
    | 0x4a => step (pc+1) (a/2) x z group (a/2 == 0) (a%2 == 1)
    | 0x60 => some 256
    | _ => none

def key (r : ROM) (a b : Nat) :=
  decode r b 40 0x95a5 (a%16) 16 0 0 false false

def checkKey (r : ROM) (a b : Nat) :=
  match key r a b with
  | none => false
  | some v => (v == 256 || decide (v ≤ 97)) &&
    ((v == 18) == (a == 15 && b/16%8 == 2))

def table (r : ROM) := (List.range 16).all fun a ↦ (List.range 256).all (checkKey r a)

def target (r : ROM) (v : Nat) :=
  JumpEngine.target r 0x9664 (JumpEngine.inc (BitVec.ofNat 8 v <<< 1))

def jumps (r : ROM) := (List.range 256).all fun v ↦
  (target r v == 0x9806) == (v == 18 || v == 146)

theorem classified (tab : table r = true) (jump : jumps r = true)
    (hi : r (p+1) < 256) (idx : key r (r p) (r (p+1)) = some v)
    (valid : v < 256) (hit : target r v = 0x9806) : castle r p = true := by
  have h := List.all_eq_true.mp jump v (List.mem_range.mpr valid)
  simp [hit] at h
  have g := List.all_eq_true.mp (List.all_eq_true.mp tab (r p%16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))) _ (List.mem_range.mpr hi)
  have same : key r (r p%16) (r (p+1)) = some v := by simpa [key] using idx
  simp only [checkKey,same,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  have eq : v = 18 := by omega
  simpa [castle,eq] using g.2.symm

end Speedrun.Warps.CastleRender
#print axioms Speedrun.Warps.CastleRender.classified
