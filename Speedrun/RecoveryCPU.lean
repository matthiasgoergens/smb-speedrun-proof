import Speedrun.MotionCap
import Speedrun.Recovery

namespace Speedrun.Selector
open NES World11.Accel Warps.Recovery

/-- At a reset, the saved absolute speed may be stale, so accept
either land table. At positive speed require the ordinary selector.
The filtered buttons may differ from those used for facing. -/
theorem motion_recovery (code : MotionCode rom) (s : CPU) (x : Byte)
    (f : Frame) (i : Input) (ready : f.Ready)
    (speed : velocity s.ram = f.base i)
    (face : (s.ram 0x33).toNat = f.face)
    (raw : (s.ram 12).toNat = i.mask.val)
    (buttons : Fin 4) (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (spring : s.ram 0x70e = 0)
    (land : ∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t)
    (table : 256 ≤ f.velocity.units →
      limits s.ram = physics false (f.mode i) f.fast false f.turn) :
    ∃ w : Velocity, Step f.velocity.units w.units f.face (f.next i).face ∧
      ∀ test : Int → Velocity → Nat → Bool,
        motion rom i.air s x (fun r _ ↦ test (position r).position.units (velocity r)
          (r 0x33).toNat) =
        test (((position s.ram).position.units + 16*(w.units/256)) % 16777216)
          w (f.next i).face := by
  let w := nextSpeed s.ram i.air buttons
  have bounded := f.base_bounded i ready
  have gain (p : Pace) (h t : Bool) (ok : p ≠ .swim)
      (eq : limits s.ram = physics false p h false t) :
      w.units ≤ max ((f.base i).units + (physics false p h false t).adder) 0 := by
    unfold w nextSpeed
    split
    · rw [speed]
      omega
    · rw [speed,eq]
      exact (friction_change _ _ _ _ _ ok bounded).gain
  obtain ⟨p,h,t,ok,eq⟩ := land
  have rule := f.rule i 22 ready (by omega)
  refine ⟨w,?_,?_⟩
  · by_cases pos : 256 ≤ f.velocity.units
    · have pace : f.mode i ≠ .swim := by
        rcases rule.pace with e|e <;> simp [e]
      exact ofGain rule (gain _ _ _ pace (table pos))
    · have := gain p h t ok eq
      have reset := rule.reset
      simp only [Frame.project] at reset
      have small : (physics false p h false t).adder ≤ 456 := by
        cases p <;> cases h <;> cases t <;> decide
      constructor <;> intros <;> omega
  · intro test
    have right : (s.ram 0x456).toNat < 128 := by
      change (limits s.ram).right.val < 128
      rw [eq]
      cases p <;> simp [physics] <;> decide
    rw [motion_facing code i.air s x buttons filtered right
      (fun q z d ↦ test q.position.units z d.toNat)]
    have same : (facing s.ram i.air 0x33).toNat = (f.next i).face := by
      have zero : s.ram 12 = 0 ↔ i.mask.val = 0 := by simp [← BitVec.toNat_inj,raw]
      simp only [facing,Frame.next,zero]
      split <;> assumption
    have units : w.units / 256 = signedByte w.speed := by unfold Velocity.units; omega
    have result := ((position s.ram).move_correct w.speed).1
    rw [HorizontalPosition.integrate_units,← units] at result
    simp only [same,spring,PlayerX.playerMove,show (0 : Byte).toFin = 0 by rfl,↓reduceIte]
    exact congrArg (fun z ↦ test z w (f.next i).face) result

end Speedrun.Selector
#print axioms Speedrun.Selector.motion_recovery
