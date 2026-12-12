import Speedrun.AreaStreak

namespace Speedrun.Warps.ScreenSetup
open Selector Selector.AreaCycle

/-- A setup batch calls the parser directly. Check its task selector
and the decrement after an arbitrary returning handler. -/
def call (r : ROM) (s : CPU) (test : Nat → Byte → Bool) :=
  prepare r s fun a b ctrl =>
    dispatch r {s with a := a} fun pc =>
      finish r (patch s b ctrl) (fun _ next _ => test pc next)

theorem tick (area : AreaCycle.Code r) (s : CPU) (small : (s.ram 0x71f).toNat < 8)
    (effect : ∀ test, call r s test = test pc next) :
    next.toNat = (if (s.ram 0x71f).toNat = 0 then 7 else (s.ram 0x71f).toNat-1) ∧
    (pc = 0x92db ↔ (s.ram 0x71f).toNat = 1 ∨ (s.ram 0x71f).toNat = 5) := by
  have eq := effect (fun p b => p == pc && b == next)
  unfold call at eq
  have prep (k : Byte → Byte → Byte → Bool) :
      prepare r s k = k (index (task (s.ram 0x71f))) (task (s.ram 0x71f)) (s.ram 0x773) := by
    rw [area.prepareCode]
    simp only [choose,inv,equal,task,Bool.not_eq_true',beq_eq_false_iff_ne]
    split <;> simp_all <;> rfl
  rw [prep] at eq
  have width := (show ∀ b : Byte, b.toNat < 8 → (index (task b)).toNat < 8
    by decide +kernel) _ small
  let i : Fin 8 := ⟨_,width⟩
  have step (a : Fin 8) (b ctrl : Byte) :
      dispatch r {s with a := BitVec.ofNat 8 a.val} (fun p =>
        finish r (patch s b ctrl) (fun _ v _ => p == pc && v == next)) =
        (AreaCycle.target a.val == pc && b-1 == next) := by
    rw [area.jumpCode s _ a,area.finishCode]
    simp [patch,CPU.store,choose]
    cases inv (equal (b - 1) 0) <;> simp
  have changeTask := step i (task (s.ram 0x71f)) (s.ram 0x773)
  simp [i] at changeTask
  rw [changeTask] at eq
  simp at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact (show ∀ b : Byte, b.toNat < 8 →
    (task b - 1).toNat = (if b.toNat = 0 then 7 else b.toNat-1) ∧
    (AreaCycle.target (index (task b)).toNat = 0x92db ↔ b.toNat = 1 ∨ b.toNat = 5)
      by decide +kernel) _ small

def initialise (r : ROM) (s : CPU) (test : Byte → Bool) :=
  run r (.before 0x902f) (fun m => test (m 0x71e)) 3 0x902a s

/-- Either the inner loop repeats or the next screen update can
start another batch. Falling through to $86F6 ends construction. -/
def resumeSetup (r : ROM) (s : CPU) (test : Byte → Bool) :=
  run r (.before 0x86e9) (fun m => test (m 0x71e)) 5 0x86ec s ||
  run r (.before 0x86f9) (fun m => test (m 0x71e)) 5 0x86ec s

def invoke (r : ROM) (s : CPU) (test : CPU → Bool) :=
  execute r (.call 0x86e9 0x92b0) test 1 0x86e9 s 0 []

structure Control (r : ROM) : Prop where
  direct : ∀ s test, invoke r s test = test s
  start : ∀ s test, initialise r s test = test 11
  more : ∀ s test, resumeSetup r s test =
    let k := s.ram 0x71e
    choose (inv (equal (s.ram 0x71f) 0)) (test k) false ||
    choose (inv (equal (s.ram 0x71f) 0)) false (choose (inv (k-1).msb) (test (k-1)) false)

/-- Bound each parser entry, including the one that ends setup.
Start at most at page 12 with the column and task low bytes zero.
The handler must return the task count and preserve the batch counter. -/
inductive Entry (r control : ROM) : Nat → Byte → Byte → Prop where
  | load (s : CPU) (page : p ≤ 12) (init : ∀ test, initialise control s test = test k) :
      Entry r control (16*p) 0 k
  | step (s u : CPU) (prev : Entry r control c (s.ram 0x71f) (u.ram 0x71e))
      (effect : ∀ test, invoke control s (fun v => call r v test) = test pc (u.ram 0x71f))
      (again : ∀ test, resumeSetup control u test = test k) :
      Entry r control (if pc = 0x92db then c+1 else c) (u.ram 0x71f) k

private def remaining (t : Nat) := if t = 0 then 2 else (t+3)/4

theorem setupBound {control : ROM} (area : AreaCycle.Code r) (ctrl : Control control)
    (path : Entry r control c t k) :
    t.toNat < 8 ∧ k.toNat ≤ 11 ∧ c + 2*k.toNat + remaining t.toNat ≤ 216 := by
  induction path with
  | load s page init =>
    have eq := init (fun b => b == 11)
    rw [ctrl.start] at eq
    simp at eq
    subst_vars
    simp [remaining]
    omega
  | @step c pc k s u prev effect again ih =>
    obtain ⟨taskEq,increment⟩ := tick area s ih.1
      (fun test => (ctrl.direct s (fun v => call r v test)).symm.trans (effect test))
    have eq := again (fun b => b == k)
    rw [ctrl.more] at eq
    have dec : (u.ram 0x71f = 0 ∧ k.toNat+1 = (u.ram 0x71e).toNat) ∨
        (u.ram 0x71f ≠ 0 ∧ k.toNat = (u.ram 0x71e).toNat) := by
      have table : ∀ b : Byte, b.toNat ≤ 11 → (b-1).msb = false → (b-1).toNat+1 = b.toNat :=
        by decide +kernel
      by_cases zero : u.ram 0x71f = 0
      · simp [choose,equal,inv,zero] at eq
        left
        exact ⟨zero,by rw [← eq.2]; exact table _ ih.2.1 eq.1⟩
      have invEq : inv (equal (u.ram 0x71f) 0) = true := by simp [inv,equal]; exact zero
      rw [invEq] at eq
      simp [choose] at eq
      exact .inr ⟨zero,congrArg BitVec.toNat eq.symm⟩
    unfold remaining at *
    have z : u.ram 0x71f = 0 ↔ (u.ram 0x71f).toNat = 0 := by
      exact (show ∀ x : Byte, x = 0 ↔ x.toNat = 0 by decide +kernel) _
    rw [z, Ne, z] at dec
    split at ih <;> split at taskEq <;> split <;> split <;> omega

#print axioms setupBound

end Speedrun.Warps.ScreenSetup
