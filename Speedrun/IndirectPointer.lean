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

end Speedrun.Warps.IndirectPath
#print axioms Speedrun.Warps.IndirectPath.Title.range
