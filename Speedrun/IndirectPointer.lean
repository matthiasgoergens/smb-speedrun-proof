import Speedrun.IndirectPath
import Speedrun.Buffer
import Speedrun.AreaLoop

namespace Speedrun.Warps.IndirectPath
open Selector

def bump (b : Byte) := BitVec.ofNat 8 (b.toNat+1)

def again (lo hi y : Byte) (test : Byte → Byte → Byte → Bool) :=
  choose (inv (equal hi 4)) (test lo hi y)
    (choose (inv (ge y 58)) (test lo hi y) false)

def advance (lo hi y : Byte) (test : Byte → Byte → Byte → Bool) :=
  choose (inv (equal (bump y) 0)) (again lo hi (bump y) test)
    (again lo (bump hi) (bump y) test)

def project (test : Byte → Byte → Byte → Bool) (s : CPU) :=
  test (s.ram 0) (s.ram 1) s.y

def address (s : CPU) :=
  ((s.ram 0).toNat + 256*(s.ram 1).toNat + s.y.toNat)%65536

structure TitleCode (r : ROM) : Prop where
  init : ∀ s x test, execute r (.before 0x871c) (project test) 7 0x870e s x [] =
    test 0 3 0
  write : ∀ s x test, execute r (.before 0x871e) test 2 0x871c s x [] =
    if address s < 2048 then test (s.store (address s) s.a) else false
  step : ∀ s x test, execute r (.before 0x871c) (project test) 10 0x871e s x [] =
    advance (s.ram 0) (s.ram 1) s.y test

/-- Only the pointer and index cross a loop boundary. The PPU
read, accumulator, flags and other RAM may vary on each pass. -/
inductive Title (r : ROM) : Nat → CPU → Prop
  | start (s : CPU) (x : Byte) (t : CPU) :
      (∀ test, execute r (.before 0x871c) (project test) 7 0x870e s x [] =
        project test t) → Title r 0 t
  | next (prev : Title r i s) (x : Byte) (t : CPU) :
      (∀ test, execute r (.before 0x871e) (fun u ↦
        execute r (.before 0x871c) (project test) 10 0x871e u x [])
        2 0x871c s x [] = project test t) → Title r (i+1) t

def atIndex (i : Nat) (lo hi y : Byte) :=
  decide (i < 314 ∧ lo = 0 ∧ 3 ≤ hi.toNat ∧
    256*hi.toNat + y.toNat = 768+i)

unseal choose inv equal ge in
theorem progress {lo hi y : Byte} (ok : atIndex i lo hi y = true)
    (more : advance lo hi y (atIndex (i+1)) = false) :
    advance lo hi y (fun _ _ _ ↦ true) = false := by
  simp [atIndex,← BitVec.toNat_inj] at ok
  simp [advance,again,choose,inv,equal,ge,atIndex,bump,← BitVec.toNat_inj] at more ⊢
  split at more <;> split at more <;> split <;> omega

theorem Title.range (code : TitleCode r) (run : Title r i s) :
    i < 314 ∧ (s.ram 1).toNat ≤ 4 ∧ address s = 0x300+i := by
  have h : project (atIndex i) s = true := by
    induction run with
    | start s x t init => rw [← init,code.init]; rfl
    | @next i s prev x t step ih =>
      have ok := ih
      simp [project,atIndex] at ok
      have bound : 768 ≤ address s ∧ address s < 2048 := by
        simp [address,ok.2.1]
        omega
      have link (test) := step test
      simp only [code.write,ite_eq_left bound.2,code.step,CPU.store,
        ite_eq_right (show 0 ≠ address s by omega),ite_eq_right (show 1 ≠ address s by omega)] at link
      rw [← link]
      cases h : advance (s.ram 0) (s.ram 1) s.y (atIndex (i+1)) with
      | true => rfl
      | false =>
        have bad := progress ih h
        rw [link] at bad
        contradiction
  simp [project,atIndex] at h
  simp [address,h.2.1]
  omega

def column (r : ROM) (first : Bool) (s : CPU) (test : Byte → Bool) :=
  let post := fun t : CPU ↦ test (t.ram 0x6a0)
  if first then execute r (.before 0x9021) post 13 0x900a s 0 []
  else execute r .rts post 12 0x92db s 0 []

def probePage (r : ROM) (s : CPU) (x saved : Byte) (test : Byte → Bool) :=
  Buffer.probe r s x saved (fun _ h ↦ test h)

def page (m : RAM) := m 7 == 5

structure BlockCode (r : ROM) : Prop where
  probe : ∀ s x saved, probePage r s x saved (· == 5) = true
  col : ∀ first s, column r first s (fun b ↦ decide (b.toNat < 32)) = true
  setup : ∀ s : CPU, (s.ram 0x6a0).toNat < 32 → AreaLoop.setup r s page = true
  prep : ∀ s x, AreaLoop.prepare r s x page = page s.ram
  next : ∀ s x, AreaLoop.advance r s x page = page s.ram
  restore : ∀ s x, execute r (.before 0xbef4) (fun t ↦ page t.ram) 9 0xbee2 s x [] = true

/-- A prefix of renderer iterations ending just before the store.
Only the column and pointer high byte need to survive the gaps. -/
inductive Render (r : ROM) : Byte → Prop
  | first (s t : CPU) (init : Bool) :
      (∀ test, column r init s test = test (t.ram 0x6a0)) →
      (∀ test : Byte → Bool, AreaLoop.setup r t (fun m ↦ test (m 7)) = test h) → Render r h
  | row (s t : CPU) (x y b z : Byte) (u : RAM) (prev : Render r (s.ram 7)) :
      (∀ test : Byte → Bool, AreaLoop.prepare r s x (fun m ↦ test (m 7)) = test (u 7)) →
      t.ram 7 = (if 7 = AreaLoop.address u y then b else u 7) →
      (∀ test : Byte → Bool, AreaLoop.advance r t z (fun m ↦ test (m 7)) = test h) → Render r h

theorem Render.valid (code : BlockCode r) (trace : Render r h) : h = 5 := by
  induction trace with
  | first s t init col setup =>
    have small := code.col init s
    rw [col,decide_eq_true_eq] at small
    have eq := setup (· == 5)
    rw [← beq_iff_eq,← eq]
    exact code.setup t small
  | row s t x y b z u prev prep write step ih =>
    have before := prep (· == 5)
    change AreaLoop.prepare r s x page = (u 7 == 5) at before
    rw [code.prep,page,ih,beq_self_eq_true,eq_comm,beq_iff_eq] at before
    have low := (AreaLoop.bounds before y).1
    have after := step (· == 5)
    change AreaLoop.advance r t z page = _ at after
    rw [code.next,page,write,ite_eq_right (by omega),before,beq_self_eq_true,
      eq_comm,beq_iff_eq] at after
    exact after

def Block (r : ROM) (pc : Nat) (h : Byte) :=
  if pc = 0x94f7 then ∃ s x, Render r (s.ram 7) ∧
    ∀ test : Byte → Bool, AreaLoop.prepare r s x (fun m ↦ test (m 7)) = test h
  else if pc = 0xbef4 then ∃ s x, ∀ test : Byte → Bool,
    execute r (.before 0xbef4) (fun t ↦ test (t.ram 7)) 9 0xbee2 s x [] = test h
  else ∃ s x saved, ∀ test, probePage r s x saved test = test h

theorem Block.valid (code : BlockCode r) (trace : Block r pc h) : h = 5 := by
  rw [← beq_iff_eq]
  unfold Block at trace
  split at trace
  · obtain ⟨s,x,prev,eq⟩ := trace
    rw [← eq (· == 5)]
    change AreaLoop.prepare r s x page = true
    rw [code.prep,page,prev.valid code,beq_self_eq_true]
  split at trace
  · obtain ⟨s,x,eq⟩ := trace
    rw [← eq (· == 5)]
    exact code.restore s x
  obtain ⟨s,x,saved,eq⟩ := trace
  rw [← eq (· == 5)]
  exact code.probe s x saved

open TimerWrites WorldWrites

theorem onlyReset (code : Backward ps) (audit : auditPages (classify ps) 0x8000 ps = true)
    (tc : TitleCode r) (bc : BlockCode r)
    (read : fetch ps i = some w) (op : w%256 = 0x81 ∨ w%256 = 0x91)
    (entry : Entry ps (0x8000+i)) (later : Forward ps (0x8000+i) 16)
    (s : CPU) (x : Byte)
    (title : 0x8000+i = 0x871c → ∃ j, Title r j s)
    (blocks : 0x8000+i ∈ buffer → Block r (0x8000+i) (s.ram 7))
    (high : 0x700 ≤ offset w s x) : 0x8000+i = 0x90dc := by
  apply highPage code audit read op entry later s x _ _ high
  · intro pc
    obtain ⟨j,run⟩ := title pc
    exact (run.range tc).2.1
  intro pc
  rw [(blocks pc).valid bc]
  rfl

end Speedrun.Warps.IndirectPath
#print axioms Speedrun.Warps.IndirectPath.Title.range
#print axioms Speedrun.Warps.IndirectPath.onlyReset
