import Speedrun.AreaCycle

namespace Speedrun.Selector.AreaCycle

/-- The remaining subroutines can choose these control bytes. They
must preserve the parser counter. The column code is checked directly. -/
structure Effects where
  core : Byte
  render : Byte
  attributes : Byte

def patch (s : CPU) (b c : Byte) := (s.store 0x71f b).store 0x773 c

def endTask (r : ROM) (s : CPU) (e : Effects) (test : Byte → Byte → Bool)
    (b c : Byte) :=
  finish r (patch s b c) fun attr next ctrl =>
    test next (if attr then e.attributes else ctrl)

def body (r : ROM) (s : CPU) (e : Effects) (test : Byte → Byte → Bool)
    (b c : Byte) (pc : Nat) :=
  if pc = 0x92db then column r (patch s b c) (endTask r s e test)
  else if pc = 0x88ae then endTask r s e test b e.render
  else if pc = 0x93fc then endTask r s e test b e.core
  else false

/-- Compose the segments on the task and control bytes. Other CPU
state is immaterial to these projections after the scroll gate. -/
def cycle (r : ROM) (s : CPU) (e : Effects) (test : Byte → Byte → Bool) :=
  gate r s fun enter b c =>
    if enter then prepare r (patch s b c) fun a count ctrl =>
      dispatch r {s with a := a} (body r s e test count ctrl)
    else test b c

def enters (s : CPU) : Bool :=
  s.ram 0x773 != 6 && (s.ram 0x71f != 0 || !(s.ram 0x73d - 32).msb)

def outcome (b c : Byte) (e : Effects) : Byte × Byte :=
  let i := index (task b)
  (i, if i = 0 then e.attributes else
      if target i.toNat = 0x92db then c else
      if target i.toNat = 0x88ae then e.render else e.core)

private theorem gateEq (code : Code r) (s : CPU) (test : Bool → Byte → Byte → Bool) :
    gate r s test = test (enters s) (s.ram 0x71f) (s.ram 0x773) := by
  rw [code.gateCode]
  unfold branches enters
  simp only [choose,inv,equal,bne]
  cases s.ram 0x773 == 6 <;> cases s.ram 0x71f == 0 <;>
    cases (s.ram 0x73d - 32).msb <;> simp

private theorem prepEq (code : Code r) (s : CPU) (test : Byte → Byte → Byte → Bool) :
    prepare r s test =
      test (index (task (s.ram 0x71f))) (task (s.ram 0x71f)) (s.ram 0x773) := by
  rw [code.prepareCode]
  simp only [choose,inv,equal,task,Bool.not_eq_true',beq_eq_false_iff_ne]
  split <;> simp_all <;> rfl

private theorem endEq (code : Code r) (s : CPU) (e : Effects)
    (test : Byte → Byte → Bool) (b c : Byte) :
    endTask r s e test b c = test (b - 1) (if b - 1 = 0 then e.attributes else c) := by
  unfold endTask
  rw [code.finishCode]
  simp [patch,CPU.store,choose,inv,equal]
  split <;> simp_all

theorem model (code : Code r) (s : CPU) (e : Effects) (test : Byte → Byte → Bool)
    (ok : (s.ram 0x71f).toNat < 8) :
    cycle r s e test =
      let b := s.ram 0x71f
      let c := s.ram 0x773
      if enters s then test (outcome b c e).1 (outcome b c e).2 else test b c := by
  unfold cycle
  rw [gateEq code]
  split
  · rw [prepEq code]
    have width : (index (task (s.ram 0x71f))).toNat < 8 := by
      exact (show ∀ b : Byte, b.toNat < 8 → (index (task b)).toNat < 8 by decide +kernel) _ ok
    let i : Fin 8 := ⟨_,width⟩
    have jump := code.jumpCode s (body r s e test (task (s.ram 0x71f)) (s.ram 0x773)) i
    simp [i] at jump
    change dispatch r {s with a := index (task (s.ram 0x71f))}
      (body r s e test (task (s.ram 0x71f)) (s.ram 0x773)) = _
    rw [jump]
    have dec (b : Byte) : b - 1 = index b := by revert b; decide +kernel
    have col (b c : Byte) (k : Byte → Byte → Bool) :
        column r (patch s b c) k = k b c := by
      rw [code.columnCode]
      simp [choose,patch,CPU.store]
    simp only [body,outcome,col,endEq code,dec]
    have targets (n : Nat) : target n = 0x92db ∨ target n = 0x88ae ∨ target n = 0x93fc := by
      unfold target
      split <;> simp
    rcases targets (index (task (s.ram 0x71f))).toNat with eq|eq|eq <;> simp [eq]
  · rfl


/-- Remaining consecutive secondary selections before the parser must
give the primary queue a turn. A pre-existing six freezes the task. -/
def remaining (allowCore : Bool) (b : Byte) : Nat :=
  if allowCore then (b.toNat + 3) % 8 else b.toNat % 4 - b.toNat / 4

def permitted (allowCore : Bool) (e : Effects) := allowCore = true ∨ e.core ≠ 6

private theorem progress (allowed : permitted wide e) (valid : b.toNat < 8)
    (free : c ≠ 6) (secondary : (outcome b c e).2 = 6) :
    (outcome b c e).1.toNat < 8 ∧
    remaining wide (outcome b c e).1 < remaining wide b := by
  have phases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by
    clear secondary
    revert b
    decide +kernel
  unfold permitted at allowed
  cases wide <;> rcases phases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | decide +kernel | simp_all [outcome,target,index,task,remaining]

/-- The output control is the next interrupt's input. Between scroll
gates the task must survive, but a fresh override may select buffer 2
before the gate. A paused frame or a skipped gate is outside this trace. -/
inductive Streak (r : ROM) (wide : Bool) : Byte → Nat → Nat → Prop where
  | nil : Streak r wide b 0 0
  | step (s : CPU) (e : Effects) (next : Byte) :
      permitted wide e →
      (∀ test, cycle r s e test = test next 6) →
      Streak r wide next n k →
      Streak r wide (s.ram 0x71f) (n+1) (k + if s.ram 0x773 = 6 then 1 else 0)

theorem secondaryStep (code : Code r) (allowed : permitted wide e)
    (valid : (s.ram 0x71f).toNat < 8) (run : ∀ test, cycle r s e test = test next 6) :
    next.toNat < 8 ∧
      remaining wide next + 1 ≤ remaining wide (s.ram 0x71f) + if s.ram 0x773 = 6 then 1 else 0 := by
  have eq := run (fun t c => t == next && c == 6)
  rw [model code _ _ _ valid] at eq
  simp only [beq_self_eq_true,Bool.and_true] at eq
  split at eq
  · rename_i enter
    have free : s.ram 0x773 ≠ 6 := by
      intro h
      simp [enters,h] at enter
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    obtain ⟨ok,lt⟩ := progress allowed valid free eq.2
    rw [eq.1] at ok lt
    exact ⟨ok,by omega⟩
  · simp only [Bool.and_eq_true,beq_iff_eq] at eq
    rw [← eq.1,ite_eq_left eq.2]
    exact ⟨valid,Nat.le_refl _⟩

theorem bound (code : Code r) (tr : Streak r wide b n k) (valid : b.toNat < 8) :
    n ≤ k + remaining wide b := by
  induction tr with
  | nil => omega
  | step s e next allowed run tail ih =>
    obtain ⟨ok,lt⟩ := secondaryStep code allowed valid run
    specialize ih ok
    omega

theorem streak (code : Code r) (tr : Streak r wide b n k) (valid : b.toNat < 8) :
    n ≤ k + if wide then 7 else 3 := by
  have := bound code tr valid
  unfold remaining at this
  cases wide <;> simp at * <;> omega

end Speedrun.Selector.AreaCycle

#print axioms Speedrun.Selector.AreaCycle.streak
