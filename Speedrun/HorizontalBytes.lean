import Speedrun.HorizontalMotion

namespace Speedrun.NES

structure PlayerX where
  page : Fin 256
  pixel : Fin 256
  fraction : Fin 256
  deriving DecidableEq

def PlayerX.position (x : PlayerX) : HorizontalPosition :=
  ⟨256 * x.page.val + (x.pixel.val : Int), x.fraction.val⟩

def signedByte (b : Fin 256) : Int :=
  if b.val < 128 then b.val else (b.val : Int) - 256

private def byte (n : Nat) : Fin 256 := ⟨n % 256, by omega⟩

/-- Project MoveObjectHorizontally at X = 0 onto the three position bytes
and A at RTS. The first ROL saves the fractional carry in bit zero of A.
PHA saves this for the return value and ROR restores C before the pixel ADC.
Each sum below retains the ninth bit until the next ADC consumes it. -/
def PlayerX.move (x : PlayerX) (speed : Fin 256) : PlayerX × Fin 256 :=
  let lo := (16 * speed.val) % 256
  let hi := speed.val / 16
  let delta := if hi < 8 then hi else hi + 240
  let extension := if delta < 128 then 0 else 255
  let f := x.fraction.val + lo
  let carry := f / 256
  let p := x.pixel.val + delta + carry
  let h := x.page.val + extension + p / 256
  (⟨byte h, byte p, byte f⟩, byte (carry + delta))

private theorem split_speed (speed : Fin 256) :
    (if speed.val / 16 < 8 then speed.val / 16 else speed.val / 16 + 240) =
      (signedByte speed / 16 % 256).toNat ∧
    (16 * speed.val) % 256 = (16 * (signedByte speed % 16)).toNat := by
  unfold signedByte
  repeat' split
  all_goals omega

/-- Exact equality in the 24-bit address space, including page wrap.
The accumulator returned to the caller is the signed pixel displacement. -/
theorem PlayerX.move_correct (x : PlayerX) (speed : Fin 256) :
    let result := x.move speed
    let ideal := x.position.integrate (signedByte speed)
    result.1.position.units = ideal.units % 16777216 ∧
    signedByte result.2 = ideal.pixel - x.position.pixel := by
  have bounds : -128 ≤ signedByte speed ∧ signedByte speed ≤ 127 := by
    unfold signedByte
    split <;> omega
  obtain ⟨high, low⟩ := split_speed speed
  simp only [move, high, low, position, HorizontalPosition.integrate,
    HorizontalPosition.units, byte]
  generalize signedByte speed = s at *
  unfold signedByte
  simp only
  clear high low
  repeat' split
  all_goals omega

/-- The player wrapper branches directly to RTS while the jumpspring is active. -/
def PlayerX.playerMove (x : PlayerX) (speed spring : Fin 256) : PlayerX × Fin 256 :=
  if spring = 0 then x.move speed else (x, spring)

/-- Exclude leftward wrap through zero, which would look like a huge
forward jump in unsigned coordinates. Rightward wrap only reduces the gain. -/
theorem PlayerX.playerMove_cap (x : PlayerX) (speed spring : Fin 256)
    (bounded : signedByte speed ≤ 40)
    (noBorrow : 0 ≤ x.position.units + 16 * signedByte speed) :
    (x.playerMove speed spring).1.position.units - x.position.units ≤ 640 := by
  unfold playerMove
  split
  · have eq := (x.move_correct speed).1
    rw [HorizontalPosition.integrate_units] at eq
    omega
  · simp

end Speedrun.NES

#print axioms Speedrun.NES.PlayerX.move_correct
#print axioms Speedrun.NES.PlayerX.playerMove_cap
