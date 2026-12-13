import Speedrun.SkidJump

namespace Speedrun.Warps.Skid
open Selector

/-- At $DCC1 the small-player head probe has index 14. The only map
byte fixed here is the brick in column 29, row 3, possibly in use. -/
def ceilingSetup (s : CPU) (pixel y : Nat) (used : Bool) : CPU :=
  let t := (s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (pixel-256))
  { (t.store 0xce (BitVec.ofNat 8 y)).store 0x60d (if used then 0x23 else 0x52) with y := 14 }

inductive CeilingExit where
  | falling
  | rebound
  | bump

/-- Trace the probe and classification to $DCF6 or the call to $BCED. -/
def ceilingPath (rom : ROM) (s : CPU) (used : Bool) (route : CeilingExit) (test : Byte → Bool) :=
  let post := fun t : CPU ↦ test (t.ram 0x9f)
  let x : Byte := if used then 0 else 1
  let finish := match route with
    | .bump => go rom 0xdcd8 x 0xdce4 0xbced (fun t ↦ test t.a)
    | _ => fun u ↦ execute rom (.before 0xdcf6) post 10 0xdcd8 u x []
  let head := go rom 0xdf8f 0 0xdf8f 0xdfb0 (fun t ↦
    execute rom (.rtsX x) (sub rom 0xdf92 x finish) 10 0xdfb0 t 0 [])
  let branch := match route with
    | .falling => fun u ↦ execute rom (.before 0xdcf6) post 5 0xdcc9 u 0 []
    | _ => go rom 0xdcc9 0 0xdcd5 0xdf8f head
  go rom 0xdcc1 0 0xdcc1 0xe3e9 (probe rom 0xe3e9
    (go rom 0xdcc4 0 0xdcc6 0xdfa1 (sub rom 0xdfa1 0 branch))) s

/-- Resume a small-player brick bump at $BDA2, with the saved tile
and either block slot. Follow the reset, item check and two returns. -/
def ceilingReturn (rom : ROM) (s : CPU) (slot : Byte) (test : Byte → Bool) :=
  let finish := sub rom 0xbdb4 slot (sub rom 0xbd7b slot (fun t ↦
    execute rom (.before 0xdcf6) (fun u ↦ test (u.ram 0x9f)) 2 0xdce7 t slot []))
  go rom 0xbda2 slot 0xbdb1 0xbdf6 (fun t ↦
    execute rom (.rtsX slot) finish 64 0xbdf6 t slot []) (s.store 5 0x52)

def ceilingChoice (s : CPU) (used : Bool) (route : CeilingExit) (test : Byte → Bool) :=
      match route with
      | .falling => choose (inv (s.ram 0x9f).msb) (test (s.ram 0x9f)) false
      | .rebound => choose (inv (s.ram 0x9f).msb) false
          (if used then test 1 else choose (equal (s.ram 0x74e) 0) (test 1)
            (choose (inv (equal (s.ram 0x784) 0)) (test 1) false))
      | .bump => choose (inv (s.ram 0x9f).msb) false
          (if used then false else choose (equal (s.ram 0x74e) 0) false
            (choose (inv (equal (s.ram 0x784) 0)) false (test 0x52)))

def CeilingSeen (rom : ROM) (setup : CPU → Bool → CPU) (out : Byte) :=
  ∃ s used, let path := ceilingPath rom (setup s used) used
    path .falling (fun b ↦ b == out) = true ∨ path .rebound (fun b ↦ b == out) = true ∨
    (path .bump (fun b ↦ b == 0x52) = true ∧
      ∃ t slot, (slot = 0 ∨ slot = 1) ∧ ceilingReturn rom t slot (fun b ↦ b == out) = true)

theorem CeilingSeen.stopped (contact : CeilingSeen rom setup out)
    (paths : ∀ s used route test, ceilingPath rom (setup s used) used route test =
      ceilingChoice s used route test)
    (ret : ∀ s slot test, slot = 0 ∨ slot = 1 → ceilingReturn rom s slot test = test 0) :
    out.msb = false := by
  obtain ⟨s,used,path|path|⟨_,t,slot,ok,path⟩⟩ := contact
  · rw [paths s used .falling _,ceilingChoice] at path
    cases h : (s.ram 0x9f).msb <;> simp [choose,inv,h] at path
    exact path ▸ h
  · rw [paths s used .rebound _,ceilingChoice] at path
    have value : (1 : Byte) = out := by
      simp only [choose] at path
      repeat' split at path
      all_goals simp_all
    rw [← value]
    rfl
  · rw [ret t slot _ ok,beq_iff_eq] at path
    rw [← path]
    rfl

def CeilingCode (rom : ROM) :=
  (∀ s pixel y used route test, 464 ≤ pixel → pixel ≤ 471 → 73 ≤ y → y ≤ 77 →
    ceilingPath rom (ceilingSetup s pixel y used) used route test =
      ceilingChoice s used route test) ∧
  ∀ s slot test, slot = 0 ∨ slot = 1 → ceilingReturn rom s slot test = test 0

def CeilingContact (rom : ROM) (pixel y : Nat) (out : Byte) :=
  CeilingSeen rom (fun s ↦ ceilingSetup s pixel y) out

theorem CeilingContact.stopped (code : CeilingCode rom)
    (contact : CeilingContact rom pixel y out)
    (lo : 464 ≤ pixel) (hi : pixel ≤ 471) (bottom : 73 ≤ y) (top : y ≤ 77) :
    out.msb = false := by
  exact CeilingSeen.stopped contact
    (fun s used route test ↦ code.1 s pixel y used route test lo hi bottom top) code.2

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.CeilingContact.stopped
