import Speedrun.AirLanding
import Speedrun.WallMask

namespace Speedrun.Warps.Skid
open Selector NES

/-- The movement before landing may go straight through or encounter
either wall. Only a positive correction needs the link to the next
movement. Carry the speed byte and the collision mask across the gap. -/
def BeforeLanding (rom : ROM) (start stop speed nextSpeed : Int) :=
  ∃ i raw u face next air, Call rom i start raw speed u face next air ∧
    (raw < stop → ∃ (t : CPU) (side : Byte) (out : RAM),
      (side = 1 ∨ side = 2) ∧ coord t.ram = raw ∧ (velocity t.ram).units = u ∧
      -40 ≤ signedByte (velocity t.ram).speed ∧
      (∀ post, check rom post 36 0xdf4b (t.store 0 side) = post out) ∧ coord out = stop ∧
      ∃ ps, MaskSpan.Audit ps ∧ ∃ (s : CPU) (reg : Byte) (buttons : Fin 4) (air : Bool),
        MaskSpan.Span ps (out 0x490) (s.ram 0x490) ∧ s.ram 0x57 = out 0x57 ∧
        (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
        (∃ p h k, p ≠ Pace.swim ∧ limits s.ram = physics false p h false k) ∧
        motion rom air s reg (fun m _ ↦ decide ((velocity m).units = nextSpeed)) = true)

theorem BeforeLanding.forward {speed nextSpeed : Int} (code : PairCode rom)
    (slow : speed ≤ 255) (large : start+64 < stop) (right : stop < 476*256)
    (path : BeforeLanding rom start stop speed nextSpeed) : 0 ≤ nextSpeed := by
  obtain ⟨i,raw,u,face,next,air,move,link⟩ := path
  obtain ⟨step,travel,_⟩ := move.bounds code.movement
  have := step.gain
  have push : raw < stop := by omega
  obtain ⟨t,side,out,dir,rfl,rfl,range,run,rfl,ps,audit,reply⟩ := link push
  have pos := impede_position code.wall (t.store 0 side) range
    (fun x ↦ decide (x = coord out))
  rw [run,decide_eq_decide] at pos
  have eq := pos.mp rfl
  change (coord t.ram + collisionCorrection (signedByte (velocity t.ram).speed)
      (side == 1)) % 16777216 = coord out at eq
  have nonnegative : 0 ≤ coord t.ram := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin]
    omega
  have left : side = 2 := by
    rcases dir with rfl | rfl
    · simp only [collisionCorrection,beq_self_eq_true,↓reduceIte] at eq
      split at eq <;> omega
    rfl
  subst side
  have low : (velocity t.ram).units ≤ 255 := by
    simp only [collisionCorrection,show ((2 : Byte) == 1) = false by decide,
      Bool.false_eq_true,↓reduceIte] at eq
    unfold Velocity.units
    split at eq <;> omega
  exact FromPush.forward code.movement code.wall audit ⟨t,out,by
    obtain ⟨s,reg,buttons,air,rest⟩ := reply
    exact ⟨s,reg,buttons,air,range,low,run,rest⟩⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BeforeLanding.forward
