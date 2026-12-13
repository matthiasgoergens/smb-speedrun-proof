import Speedrun.DispatchPath

namespace Speedrun.Warps.IndirectPath
open TimerWrites WorldWrites

/-- Documented 6502 instruction sizes in opcode order. Zero marks
an undocumented opcode. BRK transfers to the interrupt vector. -/
def sizes : Array Nat := #[
  1,2,0,0,0,2,2,0,1,2,1,0,0,3,3,0,
  2,2,0,0,0,2,2,0,1,3,0,0,0,3,3,0,
  3,2,0,0,2,2,2,0,1,2,1,0,3,3,3,0,
  2,2,0,0,0,2,2,0,1,3,0,0,0,3,3,0,
  1,2,0,0,0,2,2,0,1,2,1,0,3,3,3,0,
  2,2,0,0,0,2,2,0,1,3,0,0,0,3,3,0,
  1,2,0,0,0,2,2,0,1,2,1,0,3,3,3,0,
  2,2,0,0,0,2,2,0,1,3,0,0,0,3,3,0,
  0,2,0,0,2,2,2,0,1,0,1,0,3,3,3,0,
  2,2,0,0,2,2,2,0,1,3,1,0,0,3,0,0,
  2,2,2,0,2,2,2,0,1,2,1,0,3,3,3,0,
  2,2,0,0,2,2,2,0,1,3,1,0,3,3,3,0,
  2,2,0,0,2,2,2,0,1,2,1,0,3,3,3,0,
  2,2,0,0,0,2,2,0,1,3,0,0,0,3,3,0,
  2,2,0,0,2,2,2,0,1,2,1,0,3,3,3,0,
  2,2,0,0,0,2,2,0,1,3,0,0,0,3,3,0]

def size (op : Nat) := sizes[op]?.getD 0

def stops (op : Nat) := [0,0x40,0x60,0x4c,0x6c].contains op

def sequential (op n : Nat) := !stops op && size op == n

/-- A normal RTS resumes after the original JSR. An interrupt
return resumes the interrupted path. Allow taken branches and
direct destinations even from unreachable instructions. RAM
jumps through the dispatcher carry its actual table lookup. -/
inductive Entry (ps : List Nat) : Nat → Prop
  | vector : fetch ps i = some w → DispatchPath.fixed (0x8000+i) w = some dest → Entry ps dest
  | transfer : fetch ps i = some w → DispatchPath.transfer ps w = some dest → Entry ps dest
  | call : Entry ps 0x8e04
  | engine : JumpEngine.Reaches ps dest → Entry ps dest
  | branch : fetch ps i = some w → w%32 = 16 → Entry ps (branchTarget (0x8000+i) w)
  | next : Entry ps (0x8000+i) → fetch ps i = some w → 1 ≤ n → n ≤ 3 →
      sequential (w%256) n = true → Entry ps (0x8000+i+n)
  | ram : Incoming ps (0x8000+i) → fetch ps i = some w → w%256 = 0x6c →
      w/256 < 0x2000 → 0x8000+i ≠ 0x8e16 → Entry ps dest
  | brk : DispatchPath.interrupted ps = false → Entry ps dest

/-- A backwards certificate. The cartridge audit checks each
possible external edge and all three predecessor offsets. -/
def blocked : List Nat := [
  0x9163,0x9164,0x916c,0x916e,0x9171,0x938d,0xa544,0xa61d,
  0xa61e,0xa620,0xa68f,0xa691,0xb05c,0xb0a8,0xb65f,0xb67c,
  0xb67e,0xc0ee,0xc2ee,0xd877,0xd879,0xd87e,0xd896,0xd8a0,
  0xd8a2,0xd8a5,0xd90f,0xd9e0,0xd9e6,0xda89,0xda8b,0xda93,
  0xda99,0xdaa2,0xdaa5,0xdaa8,0xef58,0xf029,0xf037,0xf03f,
  0xf049,0xf04b,0xf04c,0xf04e,0xf04f,0xf051,0xf053,0xf076,
  0xf07e,0xf389,0xf3f5,0xf4c7,0xf4c9,0xf7f5,0xfdb3,0xfdb5]

def clear (pc : Nat) := !blocked.contains pc

def roots (ps : List Nat) (pc w : Nat) :=
  (DispatchPath.fixed pc w).all clear && (DispatchPath.transfer ps w).all clear &&
    (w%32 != 16 || clear (branchTarget pc w))

def prior (ps : List Nat) (dest n : Nat) :=
  match fetch ps (dest-n-0x8000) with
  | none => false
  | some w => !sequential (w%256) n || !clear (dest-n)

def closed (ps : List Nat) := blocked.all fun pc ↦ [1,2,3].all (prior ps pc)

structure Backward (ps : List Nat) : Prop where
  direct : auditPages (roots ps) 0x8000 ps = true
  calls : auditPages (JumpEngine.checkCall clear ps) 0x8000 ps = true
  engine : JumpEngine.Engine (imageCode ps)
  steps : closed ps = true
  halt : DispatchPath.interrupted ps = true
  ram : ∀ i w, Incoming ps (0x8000+i) → fetch ps i = some w → w%256 = 0x6c →
    w/256 < 0x2000 → 0x8000+i = 0x8e16

theorem Entry.allowed (code : Backward ps) (h : Entry ps pc) : clear pc = true := by
  induction h with
  | vector read edge =>
    have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (verified code.direct read)).1).1
    rw [edge] at this
    exact this
  | transfer read edge =>
    have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (verified code.direct read)).1).2
    rw [edge] at this
    exact this
  | call => decide
  | engine jump => exact JumpEngine.safe code.calls code.engine jump
  | branch read op =>
    have := (Bool.and_eq_true_iff.mp (verified code.direct read)).2
    simpa [op] using this
  | @next i w n prev read lo hi step ih =>
    apply Classical.byContradiction
    intro bad
    have mem : 0x8000+i+n ∈ blocked := by simpa [clear] using bad
    have test := List.all_eq_true.mp (List.all_eq_true.mp code.steps _ mem) n (by simp; omega)
    simp [prior,read,step,ih] at test
  | ram prev read op internal other => exact (other (code.ram _ _ prev read op internal)).elim
  | brk resume => rw [code.halt] at resume; contradiction

/-- Stop checking at a control transfer. At conditional branches
either successor suffices, independently of the flags. -/
def survives (ps : List Nat) (pc : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    match fetch ps (pc-0x8000) with
    | none => true
    | some w =>
      let op := w%256
      stops op || (if op == 32 then decide (0x8000 ≤ w/256) else
        size op != 0 && (survives ps (pc+size op) k ||
          (op%32 == 16 && survives ps (branchTarget pc w) k)))

inductive Forward (ps : List Nat) : Nat → Nat → Prop
  | done : Forward ps pc 0
  | stop : fetch ps i = some w → stops (w%256) = true → Forward ps (0x8000+i) (k+1)
  | call : fetch ps i = some w → w%256 = 32 → 0x8000 ≤ w/256 → Forward ps (0x8000+i) (k+1)
  | step : fetch ps i = some w → size (w%256) ≠ 0 → w%256 ≠ 32 →
      Forward ps (0x8000+i+size (w%256)) k → Forward ps (0x8000+i) (k+1)
  | branch : fetch ps i = some w → size (w%256) ≠ 0 → w%256%32 = 16 →
      Forward ps (branchTarget (0x8000+i) w) k → Forward ps (0x8000+i) (k+1)

theorem Forward.pass (h : Forward ps pc k) : survives ps pc k = true := by
  induction h with
  | done => rfl
  | stop h t => simp [survives,h,t]
  | call h op target => simp [survives,h,op,target]
  | step h len op _ ih => simp [survives,h,len,op,ih]
  | @branch i w k h len op _ ih =>
    have other : w%256 ≠ 32 := by omega
    simp [survives,h,len,op,other,ih]

def buffer := [0x94f7,0xb9b5,0xbd4b,0xbe35,0xbef4,0xde20,0xe007]

def classify (ps : List Nat) (pc w : Nat) :=
  (w%256 != 0x81 && w%256 != 0x91) || !clear pc || !survives ps pc 16 ||
    (w%256 == 0x91 && ((pc == 0x871c && w/256%256 == 0) ||
      ((pc == 0x90dc || buffer.contains pc) && w/256%256 == 6)))

theorem sites (code : Backward ps) (audit : auditPages (classify ps) 0x8000 ps = true)
    (read : fetch ps i = some w) (op : w%256 = 0x81 ∨ w%256 = 0x91)
    (entry : Entry ps (0x8000+i)) (later : Forward ps (0x8000+i) 16) :
    w%256 = 0x91 ∧ ((0x8000+i = 0x871c ∧ w/256%256 = 0) ∨
      ((0x8000+i = 0x90dc ∨ 0x8000+i ∈ buffer) ∧ w/256%256 = 6)) := by
  have check := verified audit read
  rcases op with h|h <;> simp [classify,entry.allowed code,later.pass,h] at check ⊢
  exact check

open Speedrun.Selector

/-- Internal RAM offset for either documented indirect STA mode.
The caller supplies a RAM write. Other bus destinations are ignored. -/
def offset (w : Nat) (s : CPU) (x : Byte) :=
  let ptr := (w/256%256 + if w%256 = 0x81 then x.toNat else 0)%256
  ((s.ram ptr).toNat + 256*(s.ram ((ptr+1)%256)).toNat +
    if w%256 = 0x91 then s.y.toNat else 0)%2048

theorem highPage (code : Backward ps) (audit : auditPages (classify ps) 0x8000 ps = true)
    (read : fetch ps i = some w) (op : w%256 = 0x81 ∨ w%256 = 0x91)
    (entry : Entry ps (0x8000+i)) (later : Forward ps (0x8000+i) 16)
    (s : CPU) (x : Byte)
    (title : 0x8000+i = 0x871c → (s.ram 1).toNat ≤ 4)
    (blocks : 0x8000+i ∈ buffer → (s.ram 7).toNat = 5)
    (high : 0x700 ≤ offset w s x) : 0x8000+i = 0x90dc := by
  obtain ⟨mode,⟨pc,ptr⟩|⟨pc|pc,ptr⟩⟩ := sites code audit read op entry later
  · have := title pc
    simp [offset,mode,ptr] at high
    omega
  · exact pc
  · have := blocks pc
    simp [offset,mode,ptr] at high
    omega

end Speedrun.Warps.IndirectPath
#print axioms Speedrun.Warps.IndirectPath.Entry.allowed
#print axioms Speedrun.Warps.IndirectPath.sites
#print axioms Speedrun.Warps.IndirectPath.highPage
