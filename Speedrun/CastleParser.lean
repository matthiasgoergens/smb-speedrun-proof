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

theorem classified (tab : table r = true) (jump : jumps engine = true)
    (hi : r (p+1) < 256) (idx : key r (r p) (r (p+1)) = some v)
    (valid : v < 256) (hit : target engine v = 0x9806) : castle r p = true := by
  have h := List.all_eq_true.mp jump v (List.mem_range.mpr valid)
  simp [hit] at h
  have g := List.all_eq_true.mp (List.all_eq_true.mp tab (r p%16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))) _ (List.mem_range.mpr hi)
  have same : key r (r p%16) (r (p+1)) = some v := by simpa [key] using idx
  simp only [checkKey,same,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  have eq : v = 18 := by omega
  simpa [castle,eq] using g.2.symm

/-- Follow only the cursor bytes across omitted code. At $9656
the parser saves the old offset before calling the incrementer. -/
def advanceCursor (r : ROM) (s : CPU) (x : Byte) (test : Byte → Bool) :=
  execute r .rts (fun u ↦ test (u.ram 0x72c)) 5 0x9589 s x []

def rewindCursor (r : ROM) (s : CPU) (x : Byte) (test : Byte → Bool) :=
  execute r .rts (fun u ↦ test (u.ram 0x72c)) 3 0xc0c5 s x []

def saveCursor (r : ROM) (s : CPU) (x : Byte) (test : Byte → Byte → Bool) :=
  execute r (.call 0x965c 0x9589) (fun u ↦
    execute r .rts (fun t ↦ test (t.ram (0x72d+x.toNat)) (t.ram 0x72c))
      5 0x9589 u x []) 3 0x9656 s x []

def position (r : ROM) (s : CPU) (x : Byte) (test : Byte → Bool) :=
  execute r (.before 0x959d) (fun u ↦ test u.y) 4 0x9595 s x []

def fresh (s : CPU) (x : Byte) := (s.ram (0x730+x.toNat)).msb

def gate (r : ROM) (s : CPU) (x : Byte) :=
  execute r (.before 0x951a) (fun _ ↦ true) 5 0x9511 s x []

def Passed (r : ROM) (i : Nat) (b : Byte) :=
  ∃ s x, ptr s = base r i ∧ s.ram 0x72c = b ∧ gate r s x = true

structure CursorCode (r : ROM) : Prop where
  passed : ∀ i b, i < 34 → Passed r i b → live r i b.toNat
  advance : ∀ s x test, advanceCursor r s x test = test (inc (inc (s.ram 0x72c)))
  rewind : ∀ s x test, rewindCursor r s x test =
    test (BitVec.ofNat 8 (r (0x9bf8+s.y.toNat)))
  small : ∀ j, j < 11 → r (0x9bf8+j) < 256
  save : ∀ s (x : Byte) test, x.toNat < 3 → saveCursor r s x test =
    test (s.ram 0x72c) (inc (inc (s.ram 0x72c)))
  select : ∀ s (x : Byte) test, x.toNat < 3 → position r s x test =
    test (if fresh s x then s.y else s.ram (0x72d+x.toNat))

inductive History (r : ROM) (i : Nat) : Byte → Prop
  | start : History r i 0
  | advance (s : CPU) (x : Byte) : History r i (s.ram 0x72c) →
      Passed r i (s.ram 0x72c) →
      (∀ test, advanceCursor r s x test = test b) → History r i b
  | rewind (s : CPU) (x : Byte) : s.y.toNat < 11 →
      (∀ test, rewindCursor r s x test = test b) → History r i b

theorem History.cursor (code : CursorCode r) (area : i < 34) (h : History r i b) : Cursor r i b.toNat := by
  induction h with
  | start => exact .start
  | advance s x prev nonend link ih =>
    have same : ∀ a : Byte, (inc (inc a)).toNat = (a.toNat+2)%256 := by decide +kernel
    rename_i v
    have value := link (· == v)
    rw [code.advance,beq_self_eq_true,beq_iff_eq] at value
    rw [← value,same]
    exact ih.advance (code.passed i _ area nonend)
  | rewind s x small link =>
    rename_i v
    have value := link (· == v)
    rw [code.rewind,beq_self_eq_true,beq_iff_eq] at value
    rw [← value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (code.small _ small)]
    exact .rewind small

/-- On a new object Y still holds the current offset. For a continuing
object, allow any earlier save in this stream, even across rewinds. -/
inductive Slot (r : ROM) (i : Nat) (s : CPU) (x : Byte) : Byte → Prop
  | new (u : CPU) (next : Byte) : fresh s x = true → s.y = s.ram 0x72c →
      History r i (s.ram 0x72c) → u.ram 0x72c = s.ram 0x72c →
      (∀ test, saveCursor r u x test = test b next) → Slot r i s x b
  | active (u : CPU) (next : Byte) : fresh s x = false →
      History r i (u.ram 0x72c) →
      (∀ test, saveCursor r u x test = test (s.ram (0x72d+x.toNat)) next) →
      Slot r i s x (s.ram (0x72d+x.toNat))

theorem Slot.agree {x : Byte} (code : CursorCode r) (area : i < 34)
    (small : x.toNat < 3) (h : Slot r i s x b)
    (pos : ∀ test, position r s x test = test y) :
    y = b ∧ Cursor r i b.toNat := by
  have value := pos (· == y)
  rw [code.select _ _ _ small,beq_self_eq_true,beq_iff_eq] at value
  cases h with
  | new u next isNew same history current save =>
    have eq := save (fun a _ ↦ a == b)
    rw [code.save _ _ _ small,beq_self_eq_true,beq_iff_eq,current] at eq
    simp [isNew,same] at value
    exact ⟨value.symm.trans eq,eq ▸ history.cursor code area⟩
  | active u next busy history save =>
    have eq := save (fun a _ ↦ a == s.ram (0x72d+x.toNat))
    rw [code.save _ _ _ small,beq_self_eq_true,beq_iff_eq] at eq
    simp [busy] at value
    exact ⟨value.symm,eq ▸ history.cursor code area⟩

/-- The classifier supplies the two summands in $00 and $07.
Execute the addition, JSR and jump routine with no table size bound. -/
def sum (s : CPU) := ((s.ram 0).toNat + (s.ram 7).toNat)%256

def dispatch (r engine : ROM) (s : CPU) (x : Byte) (test : Nat → Bool) :=
  execute r (.call 0x9664 0x8e04) (fun t ↦
    JumpEngine.dispatch engine 0x9664 t x [] test) 4 0x965f s x []

def Addition (r : ROM) : Prop :=
  ∀ s x (test : Byte → Bool), execute r (.call 0x9664 0x8e04)
    (fun t ↦ test t.a) 4 0x965f s x [] = test (BitVec.ofNat 8 (sum s))

theorem dispatch_eq (add : Addition r) (code : JumpEngine.Engine engine)
    (s : CPU) (x : Byte) (test : Nat → Bool) :
    dispatch r engine s x test = test (target engine (sum s)) := by
  unfold dispatch
  simp only [code.2.2.2 0x9664 (by unfold JumpEngine.covers; decide)]
  exact add s x (fun a ↦ test (JumpEngine.target engine 0x9664 (JumpEngine.inc (a <<< 1))))

structure Parser (r engine : ROM) : Prop where
  keys : table r = true
  aliases : jumps engine = true
  cursors : CursorCode r
  add : Addition r
  jump : JumpEngine.Engine engine
  bounds : Bounds r = true
  byte : ∀ p, 0x8000 ≤ p → p < 65536 → r p < 256

structure Call (r engine : ROM) (i : Nat) (s : CPU) (x : Byte) : Prop where
  area : i < 34
  small : x.toNat < 3
  pointer : ptr s = base r i
  stages : ∃ u v y, Slot r i u x (s.ram (0x72d+x.toNat)) ∧
    (∀ test, position r u x test = test y) ∧
    (let p := base r i + y.toNat
     key r (r p) (r (p+1)) = some (sum v)) ∧
    ∀ test, dispatch r engine v x test = test 0x9806

theorem Call.selected (code : Parser r engine) (records : Code r)
    (h : Call r engine i s x) : Selected r s x i := by
  obtain ⟨u,v,y,slot,pos,idx,fire⟩ := h.stages
  obtain ⟨rfl,history⟩ := slot.agree code.cursors h.area h.small pos
  refine ⟨h.area,h.small,h.pointer,history,?_⟩
  have low := List.all_eq_true.mp code.bounds _ (List.mem_range.mpr h.area)
  simp only [decide_eq_true_eq] at low
  have bound := (history.bound records).2
  have cap : limit i ≤ 254 := by unfold limit; split <;> first | omega | split <;> omega
  have hit := fire (· == 0x9806)
  rw [dispatch_eq code.add code.jump,beq_self_eq_true,beq_iff_eq] at hit
  rw [h.pointer]
  exact classified code.keys code.aliases (code.byte _ (by omega) (by omega)) idx
    (Nat.mod_lt _ (by decide)) hit

end Speedrun.Warps.CastleRender
#print axioms Speedrun.Warps.CastleRender.classified
#print axioms Speedrun.Warps.CastleRender.History.cursor
#print axioms Speedrun.Warps.CastleRender.Slot.agree
#print axioms Speedrun.Warps.CastleRender.Call.selected
