import Speedrun.GroundSnap
import Speedrun.GapWrites
import Speedrun.ToFeet

namespace Speedrun.Warps.Skid.GroundSnap
open Selector

/-- For the three ordinary player modes the ground target rules out
both airborne dispatch slots. -/
def GroundDispatch (rom : ROM) (s : CPU) :=
  (s.ram 0x1d).toNat ≤ 2 ∧
    Air.dispatch rom s (fun pc _ _ _ _ ↦ decide (pc = 0xb35a)) = true

theorem GroundDispatch.zero (code : Air.Dispatch rom) (path : GroundDispatch rom s) :
    s.ram 0x1d = 0 := by
  obtain ⟨range,call⟩ := path
  have exclude (drop : Bool) (eq : s.ram 0x1d = if drop then (2 : Byte) else 1) : False := by
    have same : s.store 0x1d (if drop then 2 else 1) = s := by
      rw [← eq]
      unfold CPU.store
      congr 1
      funext i
      split <;> grind
    have jump := code.2 s drop (fun pc _ _ _ _ ↦ decide (pc = 0xb35a))
    dsimp only at jump
    rw [same,call] at jump
    cases drop <;> simp [choose] at jump
  have one := exclude false
  have two := exclude true
  simp only [Bool.false_eq_true,↓reduceIte] at one two
  have only : ∀ b : Byte, b.toNat ≤ 2 → b ≠ 1 → b ≠ 2 → b = 0 := by decide +kernel
  exact only _ range one two

/-- Trace the previous background checks, the writes up to ground
dispatch and the return to player control, then the sprite and
scroll paths to the next foot probes. -/
def Link (rom : ROM) (height : Int) :=
  ModeCode rom ∧ ModePath.Code rom ∧ Code rom ∧ Air.Dispatch rom ∧ ToFeet.Code rom ∧
  ∃ (ps : List Nat) (start feet dispatch : CPU) (initial exit control probe : RAM),
    Gap.Audit ps ∧ ModePath.Entry rom start feet initial ∧
    Path rom 0xdd0a initial exit ∧ Gap.Writes ps exit dispatch.ram ∧
    GroundDispatch rom dispatch ∧ Gap.Writes ps dispatch.ram control ∧
    ToFeet.Path rom 0xb12e control probe ∧ packedY probe = height

theorem Link.aligned {height : Int} (snap : SnapCode rom) (wall : ImpedeBlock rom) (link : Link rom height) :
    height % 4096 < 256 := by
  obtain ⟨mode,front,code,air,toFeet,ps,start,feet,dispatch,initial,exit,control,probe,
    audit,entry,body,before,ground,after,endPath,rfl⟩ := link
  have moving := entry.moving mode front
  have held := before.keep audit
  have zero := (held 0x1d (by decide)).trans (ground.zero air)
  obtain ⟨aligned,high,low⟩ := body.keep code snap wall moving zero
  have stopped : verticalSpeed control = 0 := by
    unfold verticalSpeed
    rw [← after.keep audit 0x9f (by decide),← held 0x9f (by decide),
      ← after.keep audit 0x433 (by decide),← held 0x433 (by decide),high,low]
    decide
  have same : packedY control = packedY probe :=
    congrArg Prod.fst (endPath.preserve toFeet (by omega))
  unfold Aligned at aligned
  rw [← same]
  unfold packedY
  rw [← after.keep audit 0xce (by decide),← held 0xce (by decide)]
  omega

end Speedrun.Warps.Skid.GroundSnap
#print axioms Speedrun.Warps.Skid.GroundSnap.Link.aligned
