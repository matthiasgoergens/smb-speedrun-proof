import Speedrun.ProbeHeight
import Speedrun.RisingForce
import Speedrun.RisingCoin

namespace Speedrun.Warps.Skid
open Selector NES

def StripCode (rom : ROM) :=
  ∀ s pixel y, 474 ≤ pixel → pixel < 478 → 72 ≤ y → y < 184 →
    leftPass rom (sideColumn s pixel y) (fun m ↦ m 0 == 1) = true

def OffsetCode (rom : ROM) :=
  (∀ (s : CPU) (test : Byte → Bool),
    execute rom (.rtsX 0) (fun t ↦ test (t.ram 4)) 8 0xe421 s 0 [0] =
      choose (inv (equal 0 0)) (test (mask (s.ram 0x86) 15)) (test (mask (s.ram 0xce) 15))) ∧
  ∀ s : CPU, execute rom (.before 0xdd3d) (fun _ ↦ true) 4 0xdd37 s 1 [] =
    choose (inv (ge (s.ram 4) 5)) false true

def OffsetPass (rom : ROM) (y : Int) :=
  ∃ s t : CPU, (t.ram 0xce).toNat = y/256 ∧
    execute rom (.rtsX 0) (fun u ↦ u.ram 4 == s.ram 4) 8 0xe421 t 0 [0] = true ∧
    execute rom (.before 0xdd3d) (fun _ ↦ true) 4 0xdd37 s 1 [] = true

theorem OffsetPass.band (code : OffsetCode rom) (pass : OffsetPass rom y) :
    1280 ≤ y%4096 := by
  obtain ⟨s,t,h,link,seen⟩ := pass
  rw [code.1 t (fun u ↦ u == s.ram 4)] at link
  simp [choose,inv,equal] at link
  have offset (u : Byte) : (mask u 15).toNat = u.toNat%16 := by revert u; decide +kernel
  rw [code.2,← link] at seen
  have test (u : Byte) : choose (inv (ge u 5)) false true = true → 5 ≤ u.toNat := by
    revert u
    decide +kernel
  have hband := test _ seen
  change 5 ≤ (mask (t.ram 0xce) 15).toNat at hband
  rw [offset] at hband
  omega

/-- Link only the stored fall byte across the dry jump and the
force selector. No conditions on A or on the prior rising force. -/
def SelectedFall (rom : ROM) (v : Int) (g : Nat) :=
  ∃ start s : CPU, start.ram 0x704 = 0 ∧ start.ram 0x1d ≠ 3 ∧ launch start.ram = true ∧
    run rom (.before 0xb51c) (fun m ↦ m 0x70a == s.ram 0x70a) 80 0xb450 start = true ∧
    verticalSpeed s.ram = v ∧
    run rom (.before 0xb3ac) (fun m ↦ decide ((m 0x709).toNat = g))
      20 0xb376 (s.store 0x704 0) = true

theorem SelectedFall.dryRate (tree : JumpTree rom) (force : ForceCode rom)
    (sel : SelectedFall rom v g) (down : 0 ≤ v) : Heights.Rate g := by
  unfold Heights.Rate
  obtain ⟨start,s,dry,free,pressed,entry,rfl,choice⟩ := sel
  have sign (u : Byte) : 0 ≤ signedByte u.toFin → u.msb = false := by
    revert u
    decide +kernel
  unfold verticalSpeed at down
  have clear := sign (s.ram 0x9f) (by omega)
  rw [force s (fun u ↦ decide (u.toNat = g))] at choice
  simp [choose,inv,clear] at choice
  have limit := launch_model tree start dry free pressed
    (fun _ _ _ _ later ↦ later == s.ram 0x70a)
  unfold Selector.vertical at limit
  rw [entry] at limit
  cases h : launchClass (start.ram 0x700) <;> rw [h] at limit <;>
    simp [initBytes,World11.Jump.gravity,beq_iff_eq] at limit <;>
    rw [← choice,← limit] <;> decide

theorem SelectedFall.rate (tree : JumpTree rom) (force : ForceCode rom)
    (sel : SelectedFall rom v g) (down : 0 ≤ v) : 96 ≤ g ∧ g ≤ 144 := by
  have dry := sel.dryRate tree force down
  unfold Heights.Rate at dry
  omega

#print axioms SelectedFall.dryRate
#print axioms SelectedFall.rate
end Speedrun.Warps.Skid
