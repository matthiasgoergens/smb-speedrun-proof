import Speedrun.SkidJump

namespace Speedrun.Warps.Skid
open Selector

/-- At $DCF6 after head processing. The two foot probes may share a
tile or straddle the boundary between columns 29 and 30. -/
def floorSetup (s : CPU) (pixel y : Nat) : CPU :=
  let a := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (pixel-256))).store 0xeb 14
  let b := (a.store 0xce (BitVec.ofNat 8 y)).store 0x70e 0
  (b.store 0x68d 0x54).store 0x68e 0x54

/-- Check both foot lookups, the tile group and spring tests, and the
height store before the down-pipe call. -/
def floorSnap (rom : ROM) (s : CPU) (test : Byte → Bool) :=
  let snap := go rom 0xdd47 1 0xdd4d 0xdee8 (fun t ↦ test (t.ram 0xce))
  let spring := go rom 0xdec4 1 0xdec4 0xdedd (sub rom 0xdedd 1 (sub rom 0xdec7 1 snap))
  let land := go rom 0xdd30 1 0xdd44 0xdec4 spring
  let floor := go rom 0xdd20 1 0xdd2d 0xdebd (sub rom 0xdebd 1 land)
  let group := go rom 0xdf9a 0 0xdf9a 0xdfb0 (fun t ↦
    execute rom (.rtsX 1) (sub rom 0xdf9d 1 floor) 10 0xdfb0 t 0 [])
  leftFoot rom s fun l ↦ rightFoot rom l fun r ↦
    execute rom (.call 0xdd1d 0xdf9a) group 10 0xdd0a r 0 [l.a]

def FloorCode (rom : ROM) :=
  ∀ s pixel y test, 464 ≤ pixel → pixel ≤ 471 → 176 ≤ y → y ≤ 180 →
    floorSnap rom (floorSetup s pixel y) test =
      choose (s.ram 0x9f).msb false (test 176)

/-- Allow earlier exits. If the down-pipe call is reached, project the Y byte there. -/
def FloorLanding (rom : ROM) (pixel y out : Nat) : Prop :=
  ∃ s : CPU, (s.ram 0x9f).msb = false ∧
    (floorSnap rom (floorSetup s pixel y) (fun _ ↦ true) = false ∨
     floorSnap rom (floorSetup s pixel y) (fun h ↦ decide (h.toNat = out)) = true)

theorem FloorLanding.snap (code : FloorCode rom) (landing : FloorLanding rom pixel y out)
    (lo : 464 ≤ pixel) (hi : pixel ≤ 471) (top : 176 ≤ y) (bottom : y ≤ 180) :
    out = 176 := by
  obtain ⟨s,down,observed⟩ := landing
  simp [fun test ↦ code s pixel y test lo hi top bottom,down,choose] at observed
  exact observed.symm

end Speedrun.Warps.Skid

#print axioms Speedrun.Warps.Skid.FloorLanding.snap
