import Speedrun.Classifier

namespace Speedrun.Warps.CastleRender.Outer
open Selector

/-- The parser either calls the object classifier or skips a record.
The skip path need not restore Y. -/
def entry := 0x9511
def object := 0x9565
def skipPC := 0x956e

def pcs := [0x9511,0x9514,0x9516,0x9518,0x951a,0x951d,0x951f,
  0x9520,0x9522,0x9523,0x9525,0x9528,0x952a,0x952d,0x9530,
  0x9531,0x9533,0x9535,0x9537,0x9539,0x953a,0x953c,0x953d,0x953f,
  0x9541,0x9544,0x9546,0x9547,0x9549,0x954b,0x954e,0x9551,
  0x9554,0x9556,0x9558,0x955b,0x955d,0x9560,0x9563,0x9565,0x956b,0x956e]

def ahead (p : Nat) :=
  (0x9520 ≤ p && p ≤ 0x9530) || p == 0x953a || p == 0x953c ||
    (0x9547 ≤ p && p ≤ 0x9551)

def ready (p : Nat) (s : CPU) :=
  p = entry ∨ p = skipPC ∨ s.y = if ahead p then inc (s.ram 0x72c) else s.ram 0x72c

def link (p : Nat) (up : Bool) :=
  pcs.contains p && (p == skipPC || ahead p == up)

def addr (r : ROM) (p : Nat) := r (p+1) + 256*r (p+2)
def rel (p arg : Nat) := if arg < 128 then p+2+arg else p+2+arg-256

def check (r : ROM) (p : Nat) :=
  let op := r p
  let a := addr r p
  let keep := fun q ↦ decide (p ≠ entry ∧ p ≠ skipPC) && link q (ahead p)
  (op == 0xac && a == 0x72c && link (p+3) false) ||
  (op == 0xc8 && !ahead p && decide (p ≠ entry ∧ p ≠ skipPC) && link (p+1) true) ||
  (op == 0x88 && ahead p && decide (p ≠ entry ∧ p ≠ skipPC) && link (p+1) false) ||
  (op == 0x0a && keep (p+1)) ||
  ([0xc9,0x29,0xb1].contains op && keep (p+2)) ||
  ([0xbd,0xad,0xcd].contains op && keep (p+3)) ||
  ([0x8d,0xee].contains op && decide (0x729 ≤ a ∧ a ≤ 0x72b) && keep (p+3)) ||
  ([0xf0,0x10,0x90,0xd0].contains op && keep (p+2) && keep (rel p (r (p+1)))) ||
  (op == 0x4c && keep a) ||
  (op == 0x20 && ((p == object && a == 0x9595) || (p == skipPC && a == 0x9589)))

def Stable (s t : CPU) := ∀ i, (i < 0x729 ∨ 0x72b < i) → t.ram i = s.ram i

theorem linked {p : Nat} {s t : CPU} (ok : ready p s)
    (next : link q (ahead p) = true) (inner : p ≠ entry ∧ p ≠ skipPC)
    (y : t.y = s.y) (same : Stable s t) : q ∈ pcs ∧ ready q t := by
  simp [link] at next
  refine ⟨next.1,?_⟩
  rcases next.2 with eq|eq
  · exact .inr (.inl eq)
  exact .inr (.inr (by rw [eq,y,same _ (by omega)]; exact
    ((ok.resolve_left inner.1).resolve_left inner.2)))

theorem changed (s : CPU) (v : Byte) (bound : 0x729 ≤ a ∧ a ≤ 0x72b) :
    Stable s (s.store a v) := by
  intro i h
  simp [CPU.store,show i ≠ a by omega]

theorem stableY {s : CPU} (ok : ready p s)
    (inner : p ≠ entry ∧ p ≠ skipPC) (up : ahead p = b)
    (next : link q (!b) = true) :
    q ∈ pcs ∧ ready q (s.ldy (if b then BitVec.ofNat 8 (s.y.toNat+255) else inc s.y)) := by
  simp [link] at next
  refine ⟨next.1,?_⟩
  rcases next.2 with eq|eq
  · exact .inr (.inl eq)
  right; right
  have y := (ok.resolve_left inner.1).resolve_left inner.2
  rw [up] at y
  cases b <;> simp [CPU.ldy,eq,y]
  exact (show ∀ x : Byte, BitVec.ofNat 8 ((inc x).toNat+255) = x by decide +kernel) _

def End (post : CPU → Bool) (stop dest : Nat) (s : CPU) :=
  ∃ t, post t = true ∧ Stable s t ∧ ready stop t ∧
    ((stop = object ∧ dest = 0x9595) ∨ (stop = skipPC ∧ dest = 0x9589))

theorem exits (checked : pcs.all (check r) = true) (mem : p ∈ pcs) (ok : ready p s)
    (run : execute r (.call stop dest) post fuel p s x [] = true) :
    End post stop dest s := by
  induction fuel generalizing p s with
  | zero => contradiction
  | succ f ih =>
    have forward {q t} (step : q ∈ pcs ∧ ready q t) (same : Stable s t)
        (go : execute r (.call stop dest) post f q t x [] = true) : End post stop dest s := by
      obtain ⟨u,res,kept,rest⟩ := ih step.1 step.2 go
      exact ⟨u,res,fun i h ↦ (kept i h).trans (same i h),rest⟩
    have plain {q t} (h : (p ≠ entry ∧ p ≠ skipPC) ∧ link q (ahead p) = true)
        (go : execute r (.call stop dest) post f q t x [] = true)
        (same : Stable s t) (y : t.y = s.y) :=
      forward (linked ok h.2 h.1 y same) same go
    have rule := List.all_eq_true.mp checked p mem
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      Bool.not_eq_true',List.contains_cons,List.contains_nil,Bool.false_eq_true,or_false] at rule
    rw [execute] at run
    rcases rule with ((((((((ld|up)|down)|asl)|two)|three)|store)|br)|jmp)|call
    · obtain ⟨⟨op,atCursor⟩,target⟩ := ld
      rw [op] at run
      simp [link] at target
      apply forward _ _ run
      · refine ⟨target.1,?_⟩
        rcases target.2 with skip|notUp
        · exact .inr (.inl skip)
        right; right
        rw [notUp]
        change s.ram (addr r p) = s.ram 0x72c
        rw [atCursor]
      exact fun _ _ ↦ rfl
    · obtain ⟨⟨⟨op,a⟩,inner⟩,target⟩ := up
      rw [op] at run
      exact forward (stableY ok inner a target) (fun _ _ ↦ rfl) run
    · obtain ⟨⟨⟨op,a⟩,inner⟩,target⟩ := down
      rw [op] at run
      exact forward (stableY ok inner a target) (fun _ _ ↦ rfl) run
    · obtain ⟨op,h⟩ := asl
      rw [op] at run
      exact plain h run (fun _ _ ↦ rfl) rfl
    · obtain ⟨op,h⟩ := two
      rcases op with op|op|op
      · rw [op] at run; exact plain h run (fun _ _ ↦ rfl) rfl
      · rw [op] at run; exact plain h run (fun _ _ ↦ rfl) rfl
      rw [op] at run
      simp only [reduceCtorEq,↓reduceIte] at run
      split at run
      · exact plain h run (fun _ _ ↦ rfl) rfl
      split at run
      · exact plain h run (fun _ _ ↦ rfl) rfl
      contradiction
    · obtain ⟨op,h⟩ := three
      rcases op with op|op|op
      · rw [op] at run
        simp only [reduceCtorEq,↓reduceIte] at run
        repeat' first | exact plain h run (fun _ _ ↦ rfl) rfl | contradiction | split at run
      · rw [op] at run; exact plain h run (fun _ _ ↦ rfl) rfl
      rw [op] at run; exact plain h run (fun _ _ ↦ rfl) rfl
    · obtain ⟨⟨op,bound⟩,h⟩ := store
      rcases op with op|op
      · rw [op] at run; exact plain h run (changed s _ bound) rfl
      rw [op] at run
      simp only [reduceCtorEq,↓reduceIte] at run
      split at run
      · exact plain h run (changed s _ bound) rfl
      contradiction
    · obtain ⟨⟨op,left⟩,right⟩ := br
      rcases op with op|op|op|op <;> rw [op] at run <;>
        simp only [reduceCtorEq,↓reduceIte,choose] at run <;> split at run
      all_goals first | exact plain left run (fun _ _ ↦ rfl) rfl
                      | exact plain right run (fun _ _ ↦ rfl) rfl
    · obtain ⟨op,h⟩ := jmp
      rw [op] at run
      exact plain h run (fun _ _ ↦ rfl) rfl
    · obtain ⟨op,h⟩ := call
      rw [op] at run
      simp only [reduceCtorEq,↓reduceIte,Exit.call.injEq] at run
      split at run
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨s,run,fun _ _ ↦ rfl,ok,h⟩
      contradiction

/-- Follow the parser until the selected JSR. The caller can
observe the whole CPU state, including the RAM and Y projections. -/
def Arrives (r : ROM) (pc target : Nat) (s t : CPU) (x : Byte) :=
  ∃ f, ∀ post, execute r (.call pc target) post (f+5) entry s x [] = post t

theorem Arrives.fields (checked : pcs.all (check r) = true)
    (path : Arrives r pc dest s t x) : Stable s t ∧ ready pc t := by
  classical
  obtain ⟨f,run⟩ := path
  have done := run (fun u ↦ decide (u = t))
  rw [decide_eq_true_eq.mpr rfl] at done
  obtain ⟨u,eq,stable,atEnd,_⟩ := exits checked (p := entry) (by decide) (.inl rfl) done
  exact (of_decide_eq_true eq) ▸ And.intro stable atEnd

theorem Arrives.objectY (checked : pcs.all (check r) = true)
    (path : Arrives r object 0x9595 s t x) :
    t.y = t.ram 0x72c ∧ t.ram 0x72c = s.ram 0x72c := by
  obtain ⟨stable,pos⟩ := path.fields checked
  have ok := (pos.resolve_left (by decide)).resolve_left (by decide)
  exact ⟨ok,stable _ (by decide)⟩


def saveFrom (r : ROM) (s : CPU) (x : Byte) (test : Byte → Byte → Bool) :=
  execute r (.call 0x965c 0x9589) (fun u ↦
    execute r .rts (fun t ↦ test (t.ram (0x72d+x.toNat)) (t.ram 0x72c))
      5 0x9589 u x []) 32 0x9616 s x []

/-- Observe the two addends immediately before LDA $00 at $965F.
A continuing object branches there. A new object's JSR at $965C
returns there after the cursor increment. -/
def reachesSum (r : ROM) (s : CPU) (x : Byte) (i : Nat) :=
  let sameSum := fun t ↦ sum t == i
  execute r (.before 0x965f) sameSum 32 0x9616 s x [] ||
    execute r (.call 0x965c 0x9589) (fun u ↦
      execute r .rts sameSum 5 0x9589 u x []) 32 0x9616 s x []

def full (r : ROM) (s : CPU) (x : Byte) (test : Classifier.Report → Bool) :=
  execute r (.before 0x9616) (fun t ↦ test (Classifier.observe t))
    (if fresh s x then 50 else 51) 0x9595 s x []

def Reached (r : ROM) (s : CPU) (x : Byte) (t : CPU) :=
  ∀ test, full r s x test = test (Classifier.observe t)

structure Branches (r : ROM) : Prop where
  classifier : Classifier.Code r
  start : ∀ s t (x : Byte), x.toNat < 3 → Reached r s x t → Classifier.Stage r s x t
  bounds : Bounds r = true
  addends : ∀ s (x : Byte) i, x.toNat < 3 → reachesSum r s x i = true →
    (Classifier.observe s).index = i
  paths : pcs.all (check r) = true
  skip : ∀ s t x, Arrives r skipPC 0x9589 s t x → gate r s x = true
  enter : ∀ s t (x : Byte), fresh s x = true →
    s.y = s.ram 0x72c → Classifier.Stage r s x t → gate r s x = true
  save : ∀ s (x : Byte) test, x.toNat < 3 → saveFrom r s x test = true →
    fresh s x = true ∧ test (s.ram 0x72c) (inc (inc (s.ram 0x72c))) = true

theorem Branches.written {x : Byte} (code : Branches r) (cpu : CursorCode r)
    (small : x.toNat < 3) (run : ∀ test, saveFrom r s x test = test old next) :
    fresh s x = true ∧ ∀ test, saveCursor r s x test = test old next := by
  have eq := run (fun a b ↦ a == old && b == next)
  simp only [beq_self_eq_true,Bool.and_self] at eq
  obtain ⟨on,both⟩ := code.save s x _ small eq
  simp only [Bool.and_eq_true,beq_iff_eq] at both
  refine ⟨on,fun test ↦ ?_⟩
  rw [cpu.save _ _ _ small,← both.1,← both.2]

/-- Either call to the incrementer. The save case links the slot
status across the classifier and the current offset to the save.
It makes no assumption about the current record being live. -/
inductive Consume (r : ROM) (i : Nat) : Byte → Byte → Prop
  | skip (s t : CPU) (x : Byte) : ptr s = base r i →
      Arrives r skipPC 0x9589 s t x →
      (∀ test, advanceCursor r t x test = test b) → Consume r i (s.ram 0x72c) b
  | save (s t u : CPU) (x saved : Byte) : x.toNat < 3 → i < 34 → ptr s = base r i →
      Arrives r object 0x9595 s t x → Reached r t x u →
      (∀ test, saveFrom r u x test = test saved b) → Consume r i (s.ram 0x72c) b

theorem Consume.history (code : Branches r) (cpu : CursorCode r)
    (prev : History r i a) (path : Consume r i a b) : History r i b := by
  cases path with
  | skip s t x ptrEq call advance =>
    have cur := (call.fields code.paths).1 0x72c (by decide)
    exact .advance t x (cur.symm ▸ prev)
      ⟨s,x,ptrEq,cur.symm,code.skip s t x call⟩ advance
  | save s t u x saved small area ptrEq call reached run =>
    have entered := code.start _ _ _ small reached
    obtain ⟨freshStart,write⟩ := code.written cpu small run
    obtain ⟨y,cur⟩ := call.objectY code.paths
    have stable := (call.fields code.paths).1
    have addrEq : ptr t = base r i := by
      rw [← ptrEq]
      unfold ptr
      rw [stable 0xe7 (by decide),stable 0xe8 (by decide)]
    have bounds := List.all_eq_true.mp code.bounds i (List.mem_range.mpr area)
    simp only [decide_eq_true_eq,← addrEq] at bounds
    obtain ⟨current,same,_⟩ := entered.fields code.classifier bounds.1 bounds.2 small
    have offset := current.trans cur
    have guard := code.enter t u x (same.symm.trans freshStart) y entered
    refine .advance u x (offset.symm ▸ prev) ⟨t,x,addrEq,cur.trans offset.symm,guard⟩ ?_
    intro test
    rw [cpu.advance]
    have eq := write (fun _ next ↦ test next)
    rw [cpu.save _ _ _ small] at eq
    exact eq

inductive Trail (r : ROM) (i : Nat) : Byte → Prop
  | start : Trail r i 0
  | consume : Trail r i a → Consume r i a b → Trail r i b
  | rewind (s : CPU) (x : Byte) : s.y.toNat < 11 →
      (∀ test, rewindCursor r s x test = test b) → Trail r i b

theorem Trail.history (code : Branches r) (cpu : CursorCode r)
    (h : Trail r i b) : History r i b := by
  induction h with
  | start => exact .start
  | consume _ path ih => exact path.history code cpu ih
  | rewind s x small read => exact .rewind s x small read

/-- A save may refer to a previous iteration in this same stream.
A new slot takes the current record of this iteration. -/
inductive Source (r : ROM) (i : Nat) (s t w : CPU) (x : Byte) : Byte → Prop
  | new (next : Byte) : Trail r i (s.ram 0x72c) →
      (∀ test, saveFrom r w x test = test b next) → Source r i s t w x b
  | active (u : CPU) (next : Byte) : fresh t x = false →
      Trail r i (u.ram 0x72c) →
      (∀ test, saveFrom r u x test = test (s.ram (0x72d+x.toNat)) next) →
      Source r i s t w x (s.ram (0x72d+x.toNat))

theorem Source.slot {x : Byte} (code : Branches r) (cpu : CursorCode r) (small : x.toNat < 3)
    (path : Arrives r object 0x9595 s t x) (stage : Classifier.Stage r t x w)
    (lo : 0x8000 ≤ ptr t) (hi : ptr t+255 < 65536) (h : Source r i s t w x b) :
    Slot r i t x b := by
  obtain ⟨pos,cur⟩ := path.objectY code.paths
  cases h with
  | new next history save =>
    obtain ⟨same,on,_⟩ := stage.fields code.classifier lo hi small
    obtain ⟨freshSlot,write⟩ := code.written cpu small save
    exact .new w next (on.symm.trans freshSlot) pos
      (cur.symm ▸ history.history code cpu) same write
  | active u next off history save =>
    have eq := (path.fields code.paths).1 (0x72d+x.toNat) (by omega)
    rw [← eq] at save ⊢
    exact .active u next off (history.history code cpu) (code.written cpu small save).2

structure Visit (r engine : ROM) (i : Nat) (s : CPU) (x : Byte) : Prop where
  area : i < 34
  small : x.toNat < 3
  pointer : ptr s = base r i
  stages : ∃ start u w v, Arrives r object 0x9595 start u x ∧
    ptr u = base r i ∧ Reached r u x w ∧
    Source r i start u w x (s.ram (0x72d+x.toNat)) ∧
    reachesSum r w x (sum v) = true ∧
    ∀ test, dispatch r engine v x test = test 0x9806

theorem Visit.call (code : Branches r) (parser : Parser r engine) (records : Code r)
    (same : Classifier.agreement r = true) (h : Visit r engine i s x) :
    Call r engine i s x := by
  obtain ⟨start,u,w,v,path,addrEq,reached,source,index,fire⟩ := h.stages
  have stage := code.start _ _ _ h.small reached
  have bounds := List.all_eq_true.mp code.bounds i (List.mem_range.mpr h.area)
  simp only [decide_eq_true_eq,← addrEq] at bounds
  have slot := source.slot code parser.cursors h.small path stage bounds.1 bounds.2
  have pos : ∀ test, position r u x test = test (Classifier.selectedY u x) :=
    fun test ↦ parser.cursors.select u x test h.small
  obtain ⟨y,cur⟩ := slot.agree parser.cursors h.area h.small pos
  have endBound := (cur.bound records).2
  have cap : limit i ≤ 254 := by unfold limit; split <;> first | omega | split <;> omega
  have result := stage.index code.classifier same bounds.1 bounds.2 parser.byte (by rw [y]; omega)
  simp only [addrEq,code.addends _ _ _ h.small index] at result
  exact ⟨h.area,h.small,h.pointer,u,v,_,slot,pos,result,fire⟩

end Speedrun.Warps.CastleRender.Outer
#print axioms Speedrun.Warps.CastleRender.Outer.Visit.call
