import Speedrun.Selector

namespace Speedrun.Warps.TimerWrites
open Speedrun.Selector

/-- Each natural holds a 256-byte page in little-endian order.
Use the following page for operands that cross the boundary. -/
def window (p : Nat) (ps : List Nat) :=
  p + 2^2048 * (ps.headD 0 % 65536)

def fetch : List Nat → Nat → Option Nat
  | [], _ => none
  | p::ps, i =>
    if i < 256 then some ((window p ps / 256^i) % 16777216)
    else fetch ps (i-256)

/-- Documented 6502 absolute memory writes including read-modify-write. -/
def width : Nat → Option Nat
  | 0x8c | 0x8d | 0x8e | 0x0e | 0x2e | 0x4e | 0x6e | 0xce | 0xee => some 0
  | 0x99 | 0x9d | 0x1e | 0x3e | 0x5e | 0x7e | 0xde | 0xfe => some 255
  | _ => none

def aliasIndex (base : Nat) := (0x78f + 2048 - base%2048)%2048

/-- Keep all possible offsets in the audit, even for data or
overlapping instructions. This projection only restricts the offset
if it could alias the timer. -/
def possible (word : Nat) :=
  match width (word%256) with
  | none => false
  | some hi => word/256 < 0x2000 && aliasIndex (word/256) ≤ hi

def direct (pc : Nat) : Bool :=
  match pc with
  | 0xc3af | 0xc4b9 | 0xc5c9 | 0xc644 | 0xc6f7 => true
  | _ => false

def indexed (pc : Nat) : Bool :=
  match pc with
  | 0xba63 | 0xc568 | 0xc9ac | 0xca4e | 0xd0c5 | 0xd136 | 0xd407 => true
  | _ => false

def known (pc word : Nat) : Bool :=
  (direct pc && word == 0x078f8d) ||
  (indexed pc && word == 0x078a9d) ||
  (pc == 0x8113 && word == 0x0780de) ||
  (pc == 0x8fed && word == 0x07809d)

def limit (base : Nat) := if base%2048 < 0x700 then 128 else 46

def check (pc word : Nat) :=
  !possible word || limit (word/256) ≤ aliasIndex (word/256) || known pc word

def scan (pc w : Nat) : Nat → Bool
  | 0 => true
  | n+1 => check (pc+n) ((w/256^n)%16777216) && scan pc w n

def verify : Nat → List Nat → Bool
  | _, [] => true
  | pc, p::ps => scan pc (window p ps) 256 && verify (pc+256) ps

theorem scan_ok (h : scan pc w n = true) (small : i < n) :
    check (pc+i) ((w/256^i)%16777216) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨top,rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : i = n
    · exact eq.symm ▸ top
    exact ih rest (by omega)

theorem verified (h : verify pc ps = true) (read : fetch ps i = some w) :
    check (pc+i) w = true := by
  induction ps generalizing pc i with
  | nil => simp [fetch] at read
  | cons p ps ih =>
    obtain ⟨top,rest⟩ := Bool.and_eq_true_iff.mp h
    rw [fetch] at read
    split at read
    · rename_i small
      cases Option.some.inj read
      exact scan_ok top small
    · rw [show pc+i = pc+256+(i-256) by omega]
      exact ih rest read

/-- Effective addresses wrap at 16 bits. An overflow by a byte
index can only reach zero page. Internal RAM has four mirrors. -/
def hits (base offset : Nat) :=
  let addr := (base+offset)%65536
  addr < 8192 ∧ addr%2048 = 0x78f

theorem index_eq (h : hits base offset) (small : offset ≤ 255) (addr : base < 65536) :
    base < 8192 ∧ offset = aliasIndex base := by
  unfold hits at h
  unfold aliasIndex
  omega

theorem small (read : fetch ps i = some w) : w < 16777216 := by
  induction ps generalizing i with
  | nil => simp [fetch] at read
  | cons p ps ih =>
    rw [fetch] at read
    split at read
    · cases Option.some.inj read
      exact Nat.mod_lt _ (by decide)
    exact ih read

theorem classify (ok : verify 0x8000 ps = true) (read : fetch ps i = some w)
    (mode : width (w%256) = some hi)
    (bound : offset ≤ hi) (hit : hits (w/256) offset) :
    limit (w/256) ≤ offset ∨ known (0x8000+i) w = true := by
  have size := small read
  have byte : hi ≤ 255 := by
    unfold width at mode
    split at mode <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega
  obtain ⟨valid,eq⟩ := index_eq hit (by omega) (by omega)
  subst offset
  have certificate := verified ok read
  simpa [check,possible,mode,valid,bound] using certificate

end Speedrun.Warps.TimerWrites
