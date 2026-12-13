import Speedrun.SkidJump

namespace Speedrun.Warps.Skid
open Selector

/-- At the first possible downward crossing of Y 160 the head
sees the empty row above the coin. The left foot sees the coin. -/
def pickupSetup (s : CPU) (pixel y : Nat) : CPU :=
  let t := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (pixel-256))).store 0xeb 14
  { ((t.store 0xce (BitVec.ofNat 8 y)).store 0x66d 0).store 0x67d 0xc2 with y := 14 }

/-- Stop at the tail jump to the tile update, after the indirect store. -/
def pickup (rom : ROM) (s : CPU) (test : Byte → Bool) :=
  let take := go rom 0xdd04 0 0xde05 0xde1c fun t ↦
    execute rom (.before 0xde22) (fun u ↦ test (u.ram 0x67d)) 4 0xde1c t 0 []
  go rom 0xdcc1 0 0xdcc1 0xe3e9 (probe rom 0xe3e9 fun t ↦
    execute rom (.before 0xdcf6) (fun u ↦ leftFoot rom u take) 2 0xdcc4 t 0 []) s

def PickupCode (rom : ROM) :=
  ∀ s pixel y test, 464 ≤ pixel → pixel ≤ 471 → 160 ≤ y → y ≤ 164 →
    pickup rom (pickupSetup s pixel y) test = test 0

/-- Once consumed, the coin stays gone. If present at the boundary,
observe its tile after the pickup or allow an earlier exit. -/
def CoinStep (rom : ROM) (pixel raw : Nat) (coin next : Bool) :=
  (coin = false → next = false) ∧
  (coin = true → 160 ≤ raw → raw ≤ 164 → ∃ s,
    pickup rom (pickupSetup s pixel raw) (fun _ ↦ true) = false ∨
    pickup rom (pickupSetup s pixel raw) (fun b ↦ (b != 0) == next) = true)

theorem CoinStep.clear (code : PickupCode rom) (step : CoinStep rom pixel raw coin next)
    (lo : 464 ≤ pixel) (hi : pixel ≤ 471) (top : 160 ≤ raw) (bottom : raw ≤ 164) :
    next = false := by
  cases coin with
  | false => exact step.1 rfl
  | true =>
    obtain ⟨s,h⟩ := step.2 rfl top bottom
    simp [fun test ↦ code s pixel raw test lo hi top bottom] at h
    exact h

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.CoinStep.clear
