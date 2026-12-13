import Speedrun.SkidProbe
import Speedrun.SkidScroll

namespace Speedrun.Warps.Skid
open Selector Selector.Background NES

structure WallByteCode (rom : ROM) : Prop where
  scroll : Scroll.Code rom
  probe : ProbeCode rom
  head : HeadCode rom
  wall : ImpedeBlock rom

/-- From the scroll call through a transfer to the wall routine.
Use the actual final RAM observation, with arbitrary input flags and
registers at the wall. No requirement on which side was hit. -/
def WallBytes (rom : ROM) (m n : RAM) :=
  ∃ (probe : RAM) (s : CPU) (es : List Event),
    Scroll.Trace rom 0xb14c m probe ∧
    Path rom 0xdcc1 (es ++ [.transfer 0xdf4b]) ∧
    Effects rom (withHead rom (BlockWrites.Trace rom 0xbced)) es probe s.ram ∧
    ∀ post, check rom post 36 0xdf4b s = post n

theorem WallBytes.keep (code : WallByteCode rom) (path : WallBytes rom m n) :
    m 0x45 = n 0x45 ∧ m 0x705 = n 0x705 ∧ m 0x700 = n 0x700 := by
  obtain ⟨probe,s,es,scroll,flow,steps,wall⟩ := path
  obtain ⟨⟨dir,_⟩,force,saved⟩ := Scroll.stableForce code.scroll scroll
  have head : HeadTrace rom probe s.ram :=
    ⟨es,[],by simpa using flow,steps⟩
  have cell := head.cell code.probe code.head
  have final : s.ram 0x45 = n 0x45 ∧ s.ram 0x705 = n 0x705 ∧ s.ram 0x700 = n 0x700 := by
    let test := fun r : RAM ↦ decide
      (s.ram 0x45 = r 0x45 ∧ s.ram 0x705 = r 0x705 ∧ s.ram 0x700 = r 0x700)
    have ok : check rom test 36 0xdf4b s = true := by
      rw [code.wall]
      simp only [choose]
      repeat' split
      all_goals exact decide_eq_true ⟨rfl,rfl,rfl⟩
    rw [wall] at ok
    exact of_decide_eq_true ok
  exact ⟨dir.trans ((cell _ (by decide) rfl).trans final.1),
    force.trans ((cell _ (by decide) rfl).trans final.2.1),
    saved.trans ((cell _ (by decide) rfl).trans final.2.2)⟩

theorem WallBytes.remainder (code : WallByteCode rom) (path : WallBytes rom m n) :
    (velocity m).units % 256 = (velocity n).units % 256 := by
  have eq := (path.keep code).2.1
  simp only [velocity,Velocity.units,BitVec.val_toFin,eq]
  omega

#print axioms WallBytes.keep
end Speedrun.Warps.Skid
