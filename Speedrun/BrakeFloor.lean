import Speedrun.SkidCPU

namespace Speedrun.Selector
open NES World11.Accel

private theorem brakeBound (s : CPU) (f : Frame) (pad : Input) (buttons : Fin 4)
    (ready : f.Ready) (speed : velocity s.ram = f.base pad)
    (land : ∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t)
    (fast : 2816 ≤ f.velocity.units) (target : Int) (range : target = 256 ∨ target = 2816)
    (margin : target + 1024 ≤ f.velocity.units) :
    target ≤ (nextSpeed s.ram pad.air buttons).units := by
  have base : f.base pad = f.velocity := by
    have high : ¬ f.magnitude < 11 := by unfold Frame.magnitude; omega
    simp [Frame.base,Frame.skid,high]
  rw [base] at speed
  unfold nextSpeed
  rw [speed]
  split
  · omega
  obtain ⟨p,h,t,_,table⟩ := land
  rw [table]
  have keep (add : Bool) : target ≤ (f.velocity.adjust (physics false p h false t) add).units := by
    obtain ⟨l,neg,pos,r,size⟩ := physics_limits false p h false t
    have floor : 16 ≤ signedByte (physics false p h false t).right := by
      cases p <;> cases h <;> cases t <;> decide
    have bounded := ready.1
    unfold Velocity.bounded speedLimit at bounded
    simp only [speedLimit, Bool.false_eq_true, ↓reduceIte] at l r bounded
    have := (f.velocity.adjust_exact (physics false p h false t) add
      (by omega) (by omega) (by omega) size).1
    unfold Velocity.units at *
    cases add <;> simp only [Bool.false_eq_true,↓reduceIte] at this <;> omega
  unfold Velocity.friction
  split
  · split
    · omega
    exact keep _
  exact keep _

/-- Even maximal braking from speed byte eleven leaves positive
speed. A positive-speed player cannot trigger the low-speed skid
reset at or above this threshold. -/
theorem fastNext (s : CPU) (f : Frame) (pad : Input) (buttons : Fin 4)
    (ready : f.Ready) (speed : velocity s.ram = f.base pad)
    (land : ∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t)
    (fast : 2816 ≤ f.velocity.units) :
    256 ≤ (nextSpeed s.ram pad.air buttons).units := by
  exact brakeBound s f pad buttons ready speed land fast _ (by decide) (by omega)

/-- At the first speed byte exceeding one pixel per tick, even a
full braking update cannot reach the low-speed skid threshold. -/
theorem burstNext (s : CPU) (f : Frame) (pad : Input) (buttons : Fin 4)
    (ready : f.Ready) (speed : velocity s.ram = f.base pad)
    (land : ∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t)
    (fast : 4352 ≤ f.velocity.units) :
    2816 ≤ (nextSpeed s.ram pad.air buttons).units := by
  exact brakeBound s f pad buttons ready speed land (by omega) _ (by decide) (by omega)

end Speedrun.Selector
#print axioms Speedrun.Selector.fastNext
#print axioms Speedrun.Selector.burstNext
