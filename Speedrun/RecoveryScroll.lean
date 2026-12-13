import Speedrun.BackgroundRecovery

namespace Speedrun.Warps.Skid.PadMotion.Transit
open Selector Selector.Background

def view (m : RAM) := ((m 0x33, m 0x45, m 0x57, m 0x6d), (m 0x86, m 0x400, m 0x700, m 0x705))
abbrev Test := (Byte × Byte × Byte × Byte) × Byte × Byte × Byte × Byte → Bool

theorem same (eq : view m = view n) : EqualMotion m n := by
  simp only [view,Prod.mk.injEq] at eq
  obtain ⟨⟨face,dir,speed,page⟩,pixel,frac,saved,force⟩ := eq
  exact ⟨by simp only [coord,position,page,pixel,frac],by simp only [velocity,speed,force],
    face,saved,dir⟩

/-- Track the saved player index across the offscreen flag call.
The three indexed stores would otherwise be able to alias $0400. -/
def save (rom : ROM) (s : CPU) (test : Byte → Test) :=
  execute rom (.before 0xf1c1) (fun u ↦
    execute rom (.call 0xf1c2 0xf1d7) (fun t ↦ test u.a (view t.ram))
      2 0xf1c1 u 0 []) 6 0xf180 s 0 []

def restore (rom : ROM) (s : CPU) (saved : Byte) (test : Test) :=
  execute rom .rts (fun t ↦ test (view t.ram)) 14 0xf1c5 s 0 [saved]

def relative (rom : ROM) (s : CPU) (test : Test) :=
  execute rom (.call 0xf142 0xf171) (fun t ↦
    execute rom .rts (fun u ↦
      execute rom .rts (fun w ↦ test (view w.ram)) 3 0xf145 u 0 [])
      7 0xf171 t 0 []) 4 0xf12a s 0 []

structure Blocks (rom : ROM) : Prop where
  push : rom 0xf1c1 = 0x48
  saveY : ∀ s test, save rom s test = test 0 (view s.ram)
  restoreY : ∀ s test, restore rom s 0 test = test (view s.ram)
  rel : ∀ s test, relative rom s test = test (view s.ram)

def stops : List Nat := [0xdc64,0xb15d,0xb013,0xf180,0xf12a]

def flow (rom : ROM) (p : Nat) : Flow :=
  if stops.contains p then .unknown else Scroll.instruction rom p

/-- Between the direction update and the background entry. Exclude
the screen clamp at $B013. Subcalls must return, and the final call
must reach the actual background entry. -/
inductive Trace (rom : ROM) : Nat → RAM → RAM → Bool → Prop where
  | background : Trace rom 0xdc64 m m true
  | done : flow rom p = .ret → Trace rom p m m false
  | pass : flow rom p = .edges xs → (.pass,q) ∈ xs →
      Trace rom q m n endFlag → Trace rom p m n endFlag
  | store : flow rom p = .edges xs → (.store a,q) ∈ xs → k ≤ Scroll.width rom p →
      Trace rom q (write m ((a+k)%2048) b) n endFlag → Trace rom p m n endFlag
  | enter : flow rom p = .edges xs → (.call a,q) ∈ xs →
      Trace rom a m n true → Trace rom p m n true
  | call : flow rom p = .edges xs → (.call a,q) ∈ xs →
      Trace rom a m t false → Trace rom q t n endFlag → Trace rom p m n endFlag
  | sprite (s u : CPU) (b : Byte) :
      save rom s (fun k z ↦ decide (k = b ∧ z = view m)) = true →
      Trace rom 0xf1d7 m u.ram false →
      restore rom u b (fun z ↦ decide (z = view n)) = true → Trace rom 0xf180 s.ram n false
  | rel (s : CPU) : relative rom s (fun z ↦ decide (z = view n)) = true →
      Trace rom 0xf12a s.ram n false

def safe (addr width : Nat) :=
  decide (addr + width < 2048) &&
    BlockWrites.fields.all (fun i ↦ decide (i < addr ∨ addr+width < i))

def edge (rom : ROM) (pcs : List Nat) (p : Nat) (e : Event × Nat) :=
  pcs.contains e.2 && match e.1 with
  | .pass => true
  | .call a => pcs.contains a
  | .store a => safe a (Scroll.width rom p)
  | .transfer _ => false

def valid (rom : ROM) (pcs : List Nat) (p : Nat) :=
  match flow rom p with
  | .edges xs => xs.all (edge rom pcs p)
  | .ret => true
  | .unknown => stops.contains p

def Code (rom : ROM) :=
  Blocks rom ∧ ∃ pcs : List Nat, 0xb14c ∈ pcs ∧ 0xf1d7 ∈ pcs ∧ pcs.all (valid rom pcs) = true

private theorem keep (m : RAM) (b : Byte) (index : k ≤ width) (ok : safe a width = true) :
    view (write m ((a+k)%2048) b) = view m := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have eq (i : Nat) (h : i ∈ BlockWrites.fields) : i ≠ (a+k)%2048 := by
    have := ok.2 i h
    omega
  simp only [view,write,ite_eq_right (eq 0x33 (by decide)),ite_eq_right (eq 0x45 (by decide)),
    ite_eq_right (eq 0x57 (by decide)),ite_eq_right (eq 0x6d (by decide)),
    ite_eq_right (eq 0x86 (by decide)),ite_eq_right (eq 0x400 (by decide)),
    ite_eq_right (eq 0x700 (by decide)),ite_eq_right (eq 0x705 (by decide))]

theorem Trace.preserve (code : Code rom) (path : Trace rom 0xb14c m n true) :
    EqualMotion m n := by
  obtain ⟨blocks,pcs,start,helper,check⟩ := code
  have next {p xs e q} (hp : p ∈ pcs) (f : flow rom p = .edges xs) (mem : (e,q) ∈ xs) :
      edge rom pcs p (e,q) = true := by
    have := List.all_eq_true.mp check p hp
    simp only [valid,f] at this
    exact List.all_eq_true.mp this _ mem
  suffices ∀ p m n endpt, Trace rom p m n endpt → p ∈ pcs → view m = view n by
    exact same (this _ _ _ _ path start)
  intro p r t endFlag run
  induction run with
  | background | done => intros; rfl
  | pass f mem _ ih =>
    intro hp
    have h := next hp f mem
    simp [edge] at h
    exact ih h
  | store f mem idx _ ih =>
    intro hp
    have h := next hp f mem
    simp only [edge,Bool.and_eq_true,List.contains_iff_mem] at h
    rw [← ih h.1,keep _ _ idx h.2]
  | enter f mem _ ih =>
    intro hp
    have h := next hp f mem
    simp [edge] at h
    exact ih h.2
  | call f mem _ _ sub ih =>
    intro hp
    have h := next hp f mem
    simp [edge] at h
    exact (sub h.2).trans (ih h.1)
  | sprite s u b saved _ restored ih =>
    intro _
    rw [blocks.saveY,decide_eq_true_eq] at saved
    rw [← saved.1,blocks.restoreY,decide_eq_true_eq] at restored
    exact saved.2.trans ((ih helper).trans restored)
  | rel s h =>
    intro _
    rw [blocks.rel,decide_eq_true_eq] at h
    exact h

#print axioms Trace.preserve
end Speedrun.Warps.Skid.PadMotion.Transit
