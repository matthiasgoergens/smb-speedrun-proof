import Speedrun.WorldWrites

namespace Speedrun.Warps.CastleRender
open Selector

/-- The 34 entries in the object pointer table, skipping the header. -/
def base (r : ROM) (i : Nat) :=
  r (0x9d2c+i) + 256*r (0x9d4e+i) + 2

/-- It suffices to enforce the terminator for two streams. Allow
all even byte offsets, including wraparound, in the other 32. -/
def limit (i : Nat) := if i = 1 then 120 else if i = 9 then 82 else 254

def live (r : ROM) (i n : Nat) := r (base r i + n) ≠ 0xfd

inductive Cursor (r : ROM) (i : Nat) : Nat → Prop
  | start : Cursor r i 0
  | advance : Cursor r i n → live r i n → Cursor r i ((n+2)%256)
  | rewind : j < 11 → Cursor r i (r (0x9bf8+j))

def row (r : ROM) (p : Nat) := r (p+1)%16

/-- Object dispatch index 18. Row F selects base 16 and the
second byte supplies the next three bits below the page flag. -/
def castle (r : ROM) (p : Nat) :=
  r p%16 == 15 && r (p+1)/16%8 == 2

def safe (r : ROM) (i : Nat) :=
  (List.range 128).all fun k ↦
    let p := base r i + 2*k
    2*k > limit i || !castle r p || decide (row r p < 11)

structure Code (r : ROM) : Prop where
  stops : r (base r 1 + 120) = 0xfd ∧ r (base r 9 + 82) = 0xfd
  rewind : (List.range 11).all (fun j ↦
    r (0x9bf8+j)%2 == 0 && decide (r (0x9bf8+j) ≤ 64)) = true
  records : (List.range 34).all (safe r) = true

theorem Cursor.bound (code : Code r) (h : Cursor r i n) : n%2 = 0 ∧ n ≤ limit i := by
  induction h with
  | start => simp
  | rewind j =>
    have := List.all_eq_true.mp code.rewind _ (List.mem_range.mpr j)
    simp at this
    unfold limit
    split <;> first | omega | split <;> omega
  | @advance n _ active ih =>
    unfold live at active
    unfold limit at *
    by_cases a : i = 1
    · subst i
      have := code.stops.1
      have : n ≠ 120 := by rintro rfl; contradiction
      simp at ih ⊢
      omega
    by_cases b : i = 9
    · subst i
      have := code.stops.2
      have : n ≠ 82 := by rintro rfl; contradiction
      simp at ih ⊢
      omega
    simp [a,b] at ih ⊢
    omega

theorem initial (code : Code r) (area : i < 34) (h : Cursor r i n)
    (kind : castle r (base r i + n) = true) : row r (base r i + n) < 11 := by
  obtain ⟨even,hi⟩ := h.bound code
  have cap : limit i ≤ 254 := by unfold limit; split <;> first | omega | split <;> omega
  have ok := List.all_eq_true.mp code.records _ (List.mem_range.mpr area)
  have test := List.all_eq_true.mp ok (n/2) (List.mem_range.mpr (by omega))
  simpa [show 2*(n/2) = n by omega,kind,Nat.not_lt.mpr hi] using test

def runRows (r : ROM) (fuel : Nat) (s : CPU) (x : Byte) (post : CPU → Bool) :=
  execute r (.before 0x9831) post fuel 0x981b s x []

def tile (r : ROM) (s : CPU) (x : Byte) :=
  let v := BitVec.ofNat 8 (r (0x97cf+s.y.toNat))
  let t := s.store ((0x6a1+x.toNat)%65536) v
  t.lda (t.ram 6)

def inc (y : Byte) := BitVec.ofNat 8 (y.toNat+1)

def down (s : CPU) :=
  {(s.store 6 (s.ram 6 - 1)) with y := inc (inc (inc (inc (inc s.y))))}

def branch (r : ROM) (f : Nat) (s : CPU) (x : Byte) (post : CPU → Bool) :=
  let t := {s with zero := equal x 11, carry := ge x 11, negative := (x-11).msb}
  choose (inv t.zero) (runRows r (f+1) t x post) (post t)

/-- Both paths through the row loop. The long path increments Y
five times and decrements the tile counter at $06. -/
def Loop (r : ROM) : Prop :=
  ∀ f s x post, runRows r (f+14) s x post =
    let t := tile r s x
    choose t.zero (branch r (f+6) t (x+1) post)
      (branch r f (down t) (x+1) post)

def outside (a : Nat) := a ≠ 6 ∧ (a < 0x6a1 ∨ 0x6ab < a)

unseal choose inv equal in
theorem unchanged (loop : Loop r) (out : outside a) (n : Nat) (s : CPU)
    (x : Byte) (post : Byte → Bool) (room : x.toNat < 11) (fuel : 13*(11-x.toNat) < n) :
    runRows r n s x (fun u ↦ post (u.ram a)) = post (s.ram a) := by
  obtain ⟨f,rfl⟩ : ∃ f, n = f+14 := ⟨n-14,by omega⟩
  rw [loop]
  have next : (x+1).toNat = x.toNat+1 :=
    (show ∀ b : Byte, b.toNat < 11 → (b+1).toNat = b.toNat+1 by decide +kernel) x room
  have path (t : CPU) (same : t.ram a = s.ram a) (g : Nat) (enough : f ≤ g) :
      branch r g t (x+1) (fun u ↦ post (u.ram a)) = post (s.ram a) := by
    simp only [branch,choose,inv,equal,Bool.not_eq_true',beq_eq_false_iff_ne]
    split
    · rename_i diff
      have ne : (x+1).toNat ≠ 11 := fun h ↦ diff (BitVec.eq_of_toNat_eq h)
      rw [unchanged loop out _ _ _ post (by omega) (by omega)]
      exact congrArg post same
    exact congrArg post same
  have away : a ≠ (0x6a1+x.toNat)%65536 := by unfold outside at out; omega
  have keep : (tile r s x).ram a = s.ram a := by simp [tile,CPU.lda,CPU.store,away]
  have keep' : (down (tile r s x)).ram a = s.ram a := by simp [down,CPU.store,out.1,keep]
  simp only [path _ keep _ (Nat.le_add_right f 6),path _ keep' f (Nat.le_refl f),choose,ite_self]
termination_by 11-x.toNat
decreasing_by omega

def paint (r : ROM) (s : CPU) (x : Byte) (post : CPU → Bool) :=
  execute r (.before 0x9831) post 147 0x9815 s x []

def Setup (r : ROM) : Prop :=
  ∀ s x post, paint r s x post =
    runRows r 144 ((s.lda 11).store 6 11) (s.ram 7) post

/-- The saved cursor belongs to the stream used by the handler.
The row comes from the same record as the dispatcher selection. -/
def Record (r : ROM) (s : CPU) :=
  ∃ i n, i < 34 ∧ Cursor r i n ∧ castle r (base r i+n) = true ∧
    (s.ram 7).toNat = row r (base r i+n)

theorem preserve (code : Code r) (setup : Setup r) (loop : Loop r)
    (record : Record r s) (x : Byte) (out : outside a) (test : Byte → Bool) :
    paint r s x (fun t ↦ test (t.ram a)) = test (s.ram a) := by
  obtain ⟨i,n,area,cursor,kind,read⟩ := record
  have bound := initial code area cursor kind
  rw [setup,unchanged loop out _ _ _ test (by omega) (by omega)]
  simp [CPU.store,CPU.lda,out.1]

theorem world (code : Code r) (setup : Setup r) (loop : Loop r)
    (record : Record r s) (x : Byte) (hit : WorldWrites.tracked a = true) (test : Byte → Bool) :
    paint r s x (fun t ↦ test (t.ram a)) = test (s.ram a) := by
  apply preserve code setup loop record x _ test
  simp [WorldWrites.tracked] at hit
  unfold outside
  omega

def ptr (s : CPU) := (s.ram 0xe7).toNat + 256*(s.ram 0xe8).toNat

def loadRow (r : ROM) (s : CPU) (x : Byte) (test : Byte → Bool) :=
  execute r (.call 0x9806 0x9bbb) (fun a ↦
    execute r .rts (fun b ↦
      execute r (.call 0x980d 0x9baf) (fun c ↦
        execute r .rts (fun d ↦
          execute r (.before 0x9815) (fun e ↦ test (e.ram 7)) 4 0x9810 d x [])
        8 0x9baf c x [])
      3 0x9809 b x [])
    10 0x9bbb a x [])
  1 0x9806 s x []

def LoadCode (r : ROM) : Prop :=
  ∀ (s : CPU) (x : Byte) (test : Byte → Bool), x.toNat < 3 →
    let p := ptr s + (s.ram (0x72d+x.toNat)).toNat
    0x8000 ≤ ptr s → p < 0xffff → (s.ram (0x72d+x.toNat)).toNat < 255 →
    loadRow r s x test = test (mask (BitVec.ofNat 8 (r (p+1))) 15)

structure Selected (r : ROM) (s : CPU) (x : Byte) (i : Nat) : Prop where
  area : i < 34
  slot : x.toNat < 3
  pointer : ptr s = base r i
  cursor : Cursor r i (s.ram (0x72d+x.toNat)).toNat
  kind : castle r (ptr s + (s.ram (0x72d+x.toNat)).toNat) = true

def Bounds (r : ROM) := (List.range 34).all fun i ↦
  decide (0x8000 ≤ base r i ∧ base r i + 255 < 65536)

unseal mask in
theorem Selected.record {t : CPU} (code : Code r) (load : LoadCode r) (bounds : Bounds r = true)
    (choice : Selected r s x i) (link : ∀ test, loadRow r s x test = test (t.ram 7)) :
    Record r t := by
  have b := List.all_eq_true.mp bounds _ (List.mem_range.mpr choice.area)
  simp only [decide_eq_true_eq] at b
  have hi := (choice.cursor.bound code).2
  have cap : limit i ≤ 254 := by unfold limit; split <;> first | omega | split <;> omega
  have pointer := choice.pointer
  have kind := choice.kind
  rw [pointer] at kind
  refine ⟨i,_,choice.area,choice.cursor,kind,?_⟩
  have eq := load s x (fun v ↦ v == t.ram 7) choice.slot
  simp only [pointer,link,beq_self_eq_true] at eq
  have h := eq b.1 (by omega) (by omega)
  rw [eq_comm,beq_iff_eq] at h
  rw [← h]
  unfold row
  generalize r _ = v
  have reduced : ∀ b : Byte, (mask b 15).toNat = b.toNat%16 := by decide +kernel
  rw [reduced,BitVec.toNat_ofNat]
  omega

end Speedrun.Warps.CastleRender
#print axioms Speedrun.Warps.CastleRender.initial
#print axioms Speedrun.Warps.CastleRender.world
#print axioms Speedrun.Warps.CastleRender.Selected.record
