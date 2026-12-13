import Speedrun.JumpEngine

namespace Speedrun.Warps.WorldWrites
open TimerWrites Speedrun.Selector

/-- Permit destinations from *any* consecutive pair of PRG bytes,
including vectors, direct operands and unaligned jump table entries.
For a normal return use the fall-through of the original JSR.
For RTI use the interrupted instruction's original incoming edge. -/
def branchTarget (pc w : Nat) :=
  (pc + 2 + 65536 + ((w/256%256 + 128)%256) - 128)%65536

/-- Include the predecessor chain of JMP ($1EB5), plus JMP ($04F0)
and the apparent world writer. The last two lines cover potential
floor stores, increments and decrements and their predecessors. -/
def forbidden := [0xa61d,0xddc7,0xd8bf,0xd8bc,0xd8ba,0xd8b8,
  0x8015,0x833b,0x9d7b,0x9d7f,0xa3dd,0xac79,0xad41,0xad43,
  0xad44,0xd2c4,0xe279]
def avoid (pc : Nat) := !forbidden.contains pc

/-- Restrict lengths only for opcodes needed by the backwards check.
The other opcodes get every length between one and three. -/
def lengthOK (op n : Nat) : Bool :=
  match op with
  | 0x31 | 0xc0 | 0xf0 | 0xb0 | 0x15 | 0x71 | 0xc9 | 0xd0 => n == 2
  | 0x08 | 0xca => n == 1
  | 0x10 | 0x16 | 0x36 | 0x56 | 0x05 | 0x06 | 0x85 | 0xa0 | 0xa9
  | 0xc6 | 0xf1 => n == 2
  | 0x20 | 0xad | 0x4e | 0x39 | 0x1d | 0x5d | 0x7e | 0xae | 0xde | 0x4d => n == 3
  | 0x0f | 0x07 | 0x42 | 0x02 | 0x03 | 0x04 | 0x23 | 0x83 | 0x93
  | 0xfb | 0x7b | 0x4b => false
  | _ => true

inductive Incoming (ps : List Nat) : Nat → Prop where
  | engine (jump : JumpEngine.Reaches ps dest) : Incoming ps dest
  | pair (read : fetch ps i = some w) : Incoming ps (w%65536)
  | branch (read : fetch ps i = some w) (op : w%32 = 16) :
      Incoming ps (branchTarget (0x8000+i) w)
  | next (prev : Incoming ps (0x8000+i)) (read : fetch ps i = some w) (size : 1 ≤ n ∧ n ≤ 3)
      (length : lengthOK (w%256) n = true) : Incoming ps (0x8000+i+n)
  | ram (prev : Incoming ps (0x8000+i)) (read : fetch ps i = some w)
      (op : w%256 = 0x6c) (internal : w/256 < 0x2000)
      (other : 0x8000+i ≠ 0x8e16) : Incoming ps dest

def targets (pc w : Nat) :=
  avoid (w%65536) && (w%32 != 16 || avoid (branchTarget pc w)) &&
    (w%256 != 0x6c || 0x2000 ≤ w/256 || pc == 0x8e16 || !avoid pc)

def before (ps : List Nat) (dest n : Nat) :=
  match fetch ps (dest-n-0x8000) with
  | none => false
  | some w => !lengthOK (w%256) n || !avoid (dest-n)

def closed (ps : List Nat) :=
  forbidden.all (fun dest => [1,2,3].all (before ps dest))

theorem excludes (calls : auditPages (JumpEngine.checkCall avoid ps) 0x8000 ps = true)
    (engine : JumpEngine.Engine (imageCode ps)) (ok : auditPages targets 0x8000 ps = true)
    (localBytes : closed ps = true) (edge : Incoming ps pc) : avoid pc = true := by
  induction edge with
  | engine jump => exact JumpEngine.safe calls engine jump
  | pair read => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (verified ok read)).1).1
  | branch read op =>
    have h := verified ok read
    simp [targets,op] at h
    exact h.1.2
  | @next i w n prev read size length ih =>
    apply Classical.byContradiction
    intro fail
    have member : 0x8000+i+n ∈ forbidden := by simpa [avoid] using fail
    have test := List.all_eq_true.mp (List.all_eq_true.mp localBytes _ member) n
      (by simp; omega)
    simp [before,read,length,ih] at test
  | ram prev read op internal other ih =>
    have h := verified ok read
    simp [targets,op,Nat.not_le.mpr internal,other,ih] at h

namespace DispatchPath

/-- Also watch the misaligned ORA two bytes before the entry.
A normal three-byte advance from there could reach $8E05. -/
def away (pc : Nat) := pc != 0x8e02 && (pc < 0x8e04 || 0x8e16 < pc)

def path := [0x8e04,0x8e05,0x8e06,0x8e07,0x8e09,0x8e0a,0x8e0c,
  0x8e0d,0x8e0f,0x8e11,0x8e12,0x8e14,0x8e16]

/-- An ordinary direct transfer, hardware vector, or indirect jump
through PRG. JSR $8E04 has its own rule. -/
def fixed (pc w : Nat) : Option Nat :=
  if pc == 0xfffa || pc == 0xfffc || pc == 0xfffe then some (w%65536)
  else none

def transfer (ps : List Nat) (w : Nat) : Option Nat :=
  let addr := w/256
  if w%256 == 0x4c || (w%256 == 0x20 && addr != 0x8e04) then some addr
  else if w%256 == 0x6c && 0x8000 ≤ addr then
    some (imageCode ps addr + 256 * imageCode ps (addr/256*256 + (addr+1)%256))
  else none

def clearTarget (v : Option Nat) := v.all away

def inputs (ps : List Nat) (pc w : Nat) :=
  clearTarget (fixed pc w) && clearTarget (transfer ps w) &&
    (w%32 != 16 || away (branchTarget pc w))

/-- Under the documented-opcode assumption the BRK handler cannot
resume at the stacked PC. Allow arbitrary resumption if the handler
differs at the vector, ORA absolute,Y, or undocumented $1A. -/
def interrupted (ps : List Nat) :=
  imageCode ps 0xfffe == 0xf0 && imageCode ps 0xffff == 0xff &&
    imageCode ps 0xfff0 == 0x19 && imageCode ps 0xfff3 == 0x1a

def widthOK (op n : Nat) : Bool :=
  match op with
  | 0x18 | 0x0a | 0xa8 | 0x68 | 0xc8 => n == 1
  | 0x15 | 0x85 | 0xb1 | 0x05 | 0x06 => n == 2
  | 0x0d => n == 3
  | 0 | 0x1b | 0x04 => false
  | _ => true

def keep (src : Nat) (tag : Option Nat) := if path.contains src then tag else none

def stepTest (ps : List Nat) (dest n : Nat) :=
  let src := dest-n
  !widthOK (imageCode ps src) n || !away src && (!path.contains src || path.contains dest)

def steps (ps : List Nat) :=
  (List.range 21).all (fun i =>
    let dest := 0x8e02+i
    away dest || [1,2,3].all (stepTest ps dest))

/-- The two possible recursive dispatchers take their accumulator
from enemy ID code. Leave every other input byte unrestricted. -/
def operandOK (pc a : Nat) :=
  (pc != 0xc88f || a < 59) && (pc != 0xc907 || a < 63)

def jumps (ps : List Nat) (pc w : Nat) :=
  w != 0x8e0420 || (List.range 256).all (fun a => !operandOK pc a ||
    away (JumpEngine.target (imageCode ps) pc (JumpEngine.inc (BitVec.ofNat 8 a <<< 1))))

def operand (ps : List Nat) (pc slot id : Nat) (test : Byte → Bool) :=
    let s : CPU := ⟨fun j => if j = 8 then BitVec.ofNat 8 slot else
      if j = 0x16+slot then BitVec.ofNat 8 id else 0,0,0,false,false,false⟩
    execute (imageCode ps) (.before pc) (fun t => test t.a)
      10 (if pc = 0xc88f then 0xc882 else 0xc905) s (BitVec.ofNat 8 slot) []

inductive Writer where
  | erase
  | stomp
  | convert

def writeID (ps : List Nat) (slot : Fin 6) (site : Writer) (s : CPU) (test : Byte → Bool) :=
  let start := match site with
    | .erase => 0xc998
    | .stomp => 0xd9b7
    | .convert => 0xe02b
  let stop := match site with
    | .erase => 0xc99e
    | .stomp => 0xd9bb
    | .convert => 0xe02f
  execute (imageCode ps) (.before stop) (fun t => test (t.ram (0x16+slot.val)))
    4 start s (BitVec.ofNat 8 slot.val) []

def normal (ps : List Nat) (a : Byte) :=
  JumpEngine.target (imageCode ps) 0xc88f (JumpEngine.inc (a <<< 1)) == 0xc8e0

/-- Enter the ordinary enemy handler through the outer table. Track
only the ID of that slot, allowing arbitrary other register state. -/
inductive Nested (ps : List Nat) (slot : Fin 6) : Nat → Prop where
  | enter (bound : kind < 79) (table : operand ps 0xc88f slot.val kind (normal ps) = true) :
      Nested ps slot kind
  | change (prior : Nested ps slot kind) (site : Writer) (s : CPU)
      (out : Byte) (store : ∀ test, writeID ps slot site s test = test out) :
      Nested ps slot out.toNat

def Source (ps : List Nat) (pc : Nat) (a : Byte) :=
  pc = 0xc88f ∨ pc = 0xc907 →
    ∃ (slot : Fin 6) (id : Nat),
      (if pc = 0xc88f then id < 79 else Nested ps slot id) ∧
      ∀ test, operand ps pc slot.val id test = test a

def Dispatch (ps : List Nat) (i dest : Nat) :=
  ∃ s x tail, Source ps (0x8000+i) s.a ∧
    ∀ test, JumpEngine.dispatch (imageCode ps) (0x8000+i) s x tail test = test dest

/-- Keep a JSR tag only along the dispatch routine. An indirect
jump via RAM may go anywhere unless a tagged path reaches $8E16. -/
inductive Trail (ps : List Nat) : Nat → Option Nat → Prop where
  | call (read : fetch ps i = some 0x8e0420) : Trail ps 0x8e04 (some i)
  | root (read : fetch ps i = some w)
      (kind : fixed (0x8000+i) w = some dest ∨ transfer ps w = some dest)
      (pair : ∃ j v, fetch ps j = some v ∧ v%65536 = dest) : Trail ps dest none
  | branch (read : fetch ps i = some w) (op : w%32 = 16) :
      Trail ps (branchTarget (0x8000+i) w) none
  | next (prev : Trail ps (0x8000+i) tag) (read : fetch ps i = some w)
      (size : 1 ≤ n ∧ n ≤ 3) (length : lengthOK (w%256) n = true)
      (width : widthOK (w%256) n = true) :
      Trail ps (0x8000+i+n) (keep (0x8000+i) tag)
  | ram (prev : Trail ps (0x8000+i) tag) (read : fetch ps i = some w)
      (op : w%256 = 0x6c) (internal : w/256 < 0x2000)
      (dispatch : 0x8000+i = 0x8e16 → ∀ j, tag = some j → Dispatch ps j dest) :
      Trail ps dest none
  | brk (resume : interrupted ps = false) : Trail ps dest none

def Good (ps : List Nat) (pc : Nat) (tag : Option Nat) :=
  away pc = true ∨ pc ∈ path ∧ ∃ i, tag = some i ∧ fetch ps i = some 0x8e0420

structure Checked (ps : List Nat) : Prop where
  fixedCode : auditPages (inputs ps) 0x8000 ps = true
  sequential : steps ps = true
  halted : interrupted ps = true
  jumpCode : auditPages (jumps ps) 0x8000 ps = true
  heads : ∀ pc a, Source ps pc a → operandOK pc a.toNat = true
  calls : auditPages (JumpEngine.checkCall avoid ps) 0x8000 ps = true
  engine : JumpEngine.Engine (imageCode ps)
  edges : auditPages targets 0x8000 ps = true
  blocked : closed ps = true
  pair : ∃ i w, fetch ps i = some w ∧ w%65536 = 0x8e04

theorem nextGood (checked : Checked ps) (good : Good ps (0x8000+i) tag)
    (read : fetch ps i = some w) (size : 1 ≤ n ∧ n ≤ 3)
    (width : widthOK (w%256) n = true) :
    Good ps (0x8000+i+n) (keep (0x8000+i) tag) := by
  by_cases far : away (0x8000+i+n) = true
  · exact .inl far
  have bounds : 0x8e02 ≤ 0x8000+i+n ∧ 0x8000+i+n ≤ 0x8e16 := by
    simp [away] at far
    omega
  have test := List.all_eq_true.mp checked.sequential (0x8000+i+n-0x8e02)
    (List.mem_range.mpr (by omega))
  rw [show 0x8e02+(0x8000+i+n-0x8e02) = 0x8000+i+n by omega] at test
  have h := List.all_eq_true.mp ((Bool.or_eq_true_iff.mp test).resolve_left far) n
    (by simp; omega)
  simp [stepTest,imageCode,read,width] at h
  rcases good with prev|⟨mem,j,rfl,jsr⟩
  · simp [prev] at h
  exact .inr ⟨h.2.resolve_left (by simp [mem]),j,by simp [keep,mem],jsr⟩

theorem output (checked : Checked ps) (word : fetch ps i = some 0x8e0420)
    (jump : Dispatch ps i dest) : Incoming ps dest ∧ Good ps dest none := by
  obtain ⟨s,x,tail,source,run⟩ := jump
  refine ⟨.engine ⟨i,s,x,tail,word,run⟩,.inl ?_⟩
  have valid := verified checked.calls word
  simp only [JumpEngine.checkCall,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq] at valid
  have test := verified checked.jumpCode word
  simp only [jumps,bne_self_eq_false,Bool.false_or] at test
  have pass := List.all_eq_true.mp test s.a.toNat (List.mem_range.mpr s.a.isLt)
  simp only [checked.heads _ _ source,Bool.not_true,Bool.false_or,BitVec.ofNat_toNat] at pass
  have result := run away
  rw [checked.engine.2.2.2 _ valid.1] at result
  exact result.symm.trans pass

theorem project (checked : Checked ps) (trail : Trail ps pc tag) :
    Incoming ps pc ∧ Good ps pc tag := by
  induction trail with
  | @call i read =>
    obtain ⟨j,w,hit,eq⟩ := checked.pair
    exact ⟨eq ▸ Incoming.pair hit,.inr ⟨by decide,i,rfl,read⟩⟩
  | root read kind pair =>
    obtain ⟨j,v,hit,rfl⟩ := pair
    refine ⟨.pair hit,.inl ?_⟩
    have roots := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (verified checked.fixedCode read)).1)
    rcases kind with vec|jump
    · have h := roots.1
      rw [vec] at h
      exact h
    have h := roots.2
    rw [jump] at h
    exact h
  | branch read op =>
    have h := verified checked.fixedCode read
    simp [inputs,op] at h
    exact ⟨.branch read op,.inl h.2⟩
  | next prev read size length width ih =>
    exact ⟨.next ih.1 read size length,nextGood checked ih.2 read size width⟩
  | @ram i tag w dest prev read op internal dispatch ih =>
    by_cases eq : 0x8000+i = 0x8e16
    · have matchTag := ih.2.resolve_left (by rw [eq]; decide)
      obtain ⟨j,marked,word⟩ := matchTag.2
      exact output checked word (dispatch eq j marked)
    have denied : Incoming ps 0xa61d := .ram ih.1 read op internal eq
    have bad := excludes checked.calls checked.engine checked.edges checked.blocked denied
    contradiction
  | brk resume => rw [checked.halted] at resume; contradiction

theorem tagged (checked : Checked ps) (trail : Trail ps 0x8e16 tag) :
    ∃ i, tag = some i ∧ fetch ps i = some 0x8e0420 :=
  ((project checked trail).2.resolve_left (by decide)).2

/-- Check a concrete sequence of instruction lengths without
including the cartridge bytes in the public sources. -/
def walk (ps : List Nat) (tag : Option Nat) (dest : Nat) : Nat → List Nat → Bool
  | pc, [] => pc == dest
  | pc, n::ns =>
    match fetch ps (pc-0x8000) with
    | none => false
    | some w =>
      0x8000 ≤ pc && 1 ≤ n && n ≤ 3 && lengthOK (w%256) n && widthOK (w%256) n &&
      keep pc tag == tag && walk ps tag dest (pc+n) ns

theorem follows (start : Trail ps pc tag) (h : walk ps tag dest pc ns = true) :
    Trail ps dest tag := by
  induction ns generalizing pc with
  | nil =>
    simp [walk] at h
    exact h ▸ start
  | cons n ns ih =>
    rw [walk] at h
    split at h
    · contradiction
    rename_i w read
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hi,lo⟩,size⟩,len⟩,width⟩,same⟩,rest⟩ := h
    have eq : 0x8000+(pc-0x8000) = pc := by omega
    have next := Trail.next (i := pc-0x8000) (n := n) (tag := tag)
      (by rw [eq]; exact start) read ⟨lo,size⟩ len width
    rw [eq,same] at next
    exact ih next rest

end DispatchPath
end Speedrun.Warps.WorldWrites
