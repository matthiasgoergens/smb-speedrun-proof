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

/-- Keep all possible offsets in the auditPages, even for data or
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

section
variable (accept : Nat → Nat → Bool)

def scan (pc w : Nat) : Nat → Bool
  | 0 => true
  | n+1 => accept (pc+n) ((w/256^n)%16777216) && scan pc w n

def auditPages : Nat → List Nat → Bool
  | _, [] => true
  | pc, p::ps => scan accept pc (window p ps) 256 && auditPages (pc+256) ps

variable {accept : Nat → Nat → Bool}

theorem scan_ok (h : scan accept pc w n = true) (small : i < n) :
    accept (pc+i) ((w/256^i)%16777216) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨top,rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : i = n
    · exact eq.symm ▸ top
    exact ih rest (by omega)

theorem verified (h : auditPages accept pc ps = true) (read : fetch ps i = some w) :
    accept (pc+i) w = true := by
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

end

abbrev verify := auditPages check

/-- Effective addresses wrap at 16 bits. An overflow by a byte
index can only reach zero page. Internal RAM has four mirrors. -/
abbrev hits (base offset : Nat) :=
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

/-- Restrict indices only in the two bands near the timer, including
their mirrors. Other indexed stores can use any byte offset. -/
def Bounded (base k : Nat) :=
  base < 8192 → 0x690 ≤ base%2048 → base%2048 ≤ 0x78f → k < limit base

/-- Between setup and the first flame, allow clears. From the first
flame to Bowser, exclude another reset and slot-five erasure.
Other shared stores and frenzy reloads need a separate justification
that their handlers can run. -/
structure Phase (access : Nat → Nat → Prop) (early : Bool) (pc k old value : Nat) : Prop where
  reload : direct pc = true → access pc old
  slot : indexed pc = true → k = 5 → (pc = 0xc9ac ∧ early = true ∧ value = 0) ∨ access pc old
  setup : pc = 0x8fed → early = true ∧ value = 0
  dec : pc = 0x8113 → k = 15 → old ≠ 0 ∧ value = old-1

def cost (pc base k : Nat) : Nat :=
  if pc = 0x8113 ∧ hits base k then 1 else 0

/-- Trace all absolute writes in the interval. Zero-page and stack
writes are disjoint. For indirect writes use physical addresses and
require the destination below page seven or outside internal RAM. -/
inductive Trace (ps : List Nat) (access : Nat → Nat → Prop) (early : Bool) : Nat → Nat → Nat → Prop
  | start (v) : Trace ps access early 0 v v
  | indirect {n v b} (prior : Trace ps access early n v b) (addr value : Nat)
      (region : addr < 0x700 ∨ 0x2000 ≤ addr) :
      Trace ps access early n v (if addr = 0x78f then value else b)
  | store {n v b i w hi k value} (prior : Trace ps access early n v b)
      (read : fetch ps i = some w) (complete : i+2 < 32768)
      (mode : width (w%256) = some hi) (index : k ≤ hi)
      (bounds : Bounded (w/256) k) (rule : Phase access early (0x8000+i) k b value) :
      Trace ps access early (n + cost (0x8000+i) (w/256) k) v
        (if hits (w/256) k then value else b)

theorem countdown (ok : verify 0x8000 ps = true) (trace : Trace ps access early n v y)
    (excluded : ∀ pc old, (early = false → 0 < old) → ¬access pc old)
    (initial : early = true → v = 0) (positive : early = false → n < v) :
    y = v-n := by
  induction trace with
  | start => simp
  | indirect prior addr value region ih =>
    rw [ite_eq_right (by omega)]
    exact ih initial positive
  | @store n v b i w hi k value prior read complete mode index bounds rule ih =>
    have prev := ih initial (fun late => by have := positive late; omega)
    have denied (pc : Nat) := excluded pc b (fun late => by have := positive late; omega)
    unfold cost
    by_cases hit : hits (w/256) k
    · rw [ite_eq_left hit]
      have cls := classify ok read mode index hit
      have byte : hi ≤ 255 := by
        unfold width at mode
        split at mode <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega
      have size := small read
      obtain ⟨lt,eq⟩ := index_eq hit (by omega) (by omega)
      have tight := bounds lt (by unfold aliasIndex at eq; omega) (by unfold aliasIndex at eq; omega)
      have site := cls.resolve_left (by omega)
      have blocked : direct (0x8000+i) = false := Bool.eq_false_iff.mpr fun h => denied _ (rule.reload h)
      simp only [known,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,blocked,
        Bool.false_eq_true,false_and,false_or] at site
      rcases site with ((⟨slot,word⟩|⟨pc,word⟩)|⟨pc,word⟩)
      · rw [word] at eq
        obtain ⟨_,first,zero⟩ := (rule.slot slot eq).resolve_right (denied _)
        rw [zero,initial first]
        simp
      · rw [word] at eq
        have dec := (rule.dec pc eq).2
        rw [ite_eq_left ⟨pc,hit⟩]
        omega
      · obtain ⟨first,zero⟩ := rule.setup pc
        rw [zero,initial first]
        simp
    simp [hit,prev]

end Speedrun.Warps.TimerWrites
