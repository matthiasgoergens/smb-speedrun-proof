import Std

namespace Speedrun.NES

/-- Unwrapped pixel coordinate with the fractional accumulator in units of 1/256 pixel. -/
structure HorizontalPosition where
  pixel : Int
  fraction : Int
  deriving DecidableEq

def HorizontalPosition.units (position : HorizontalPosition) : Int :=
  256 * position.pixel + position.fraction

/-- The arithmetic of MoveObjectHorizontally. Speed is the sign-extended
speed byte, in sixteenths of a pixel. The split reflects the signed
high nybble and the carry from adding the shifted low nybble. -/
def HorizontalPosition.integrate (position : HorizontalPosition) (speed : Int) :
    HorizontalPosition :=
  let sum := position.fraction + 16 * (speed % 16)
  ⟨position.pixel + speed / 16 + sum / 256, sum % 256⟩

theorem HorizontalPosition.integrate_units (position : HorizontalPosition) (speed : Int) :
    (position.integrate speed).units = position.units + 16 * speed := by
  simp only [integrate, units]
  omega

theorem HorizontalPosition.integrate_cap (position : HorizontalPosition) (speed cap : Int)
    (bounded : speed ≤ cap) :
    (position.integrate speed).units - position.units ≤ 16 * cap := by
  rw [integrate_units]
  omega

-- Negative motion borrows across the pixel boundary using the same accumulator.
example : (HorizontalPosition.mk 10 0).integrate (-1) = ⟨9, 240⟩ := by decide

end Speedrun.NES

#print axioms Speedrun.NES.HorizontalPosition.integrate_units

namespace Speedrun.NES

/-- The direct pixel correction in ImpedePlayerMove. A reported collision
can push forward by one pixel only when the speed byte is nonpositive. -/
def collisionCorrection (speed : Int) (direction : Bool) : Int :=
  if direction then
    if speed < 0 then 0 else -256
  else
    if speed > 0 then 0 else 256

/-- One correction at the same speed as the integration preserves the
NTSC running cap. In particular a positive push against a wall cannot
be added to a forward full-speed step. -/
theorem integrate_with_collision_cap (position : HorizontalPosition) (speed : Int)
    (direction : Bool) (bounded : speed ≤ 40) :
    (position.integrate speed).units - position.units + collisionCorrection speed direction
      ≤ 640 := by
  rw [HorizontalPosition.integrate_units]
  cases direction <;> simp only [collisionCorrection, Bool.false_eq_true, ↓reduceIte] <;>
    split <;> omega

end Speedrun.NES

#print axioms Speedrun.NES.integrate_with_collision_cap
