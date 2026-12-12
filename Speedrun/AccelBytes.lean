import Speedrun.Friction

namespace Speedrun.World11.Accel
open NES

/-- Packed bounds on the 6502 friction call. Saturating the high byte
preserves an arbitrary low byte. The floor at -5889 is -24*256+255. -/
structure Change (u w a : Int) (mode : Pace) (mask : Fin 4) : Prop where
  gain : w ≤ max (u+a) 0
  loss : min (u-a) 0 ≤ w
  cap : w ≤ 10495
  walk : mode = .walk → mask.val % 2 = 1 → w ≤ 6399
  brake : 256 ≤ u → mask.val % 2 = 0 → w ≤ max (u-a) 0
  recoil : w ≤ max (u+a) (-5889)
  rest : u = 0 → (mask.val = 0 → w = 0) ∧ (0 < w → w = a)

theorem friction_change (v : Velocity) (mode : Pace) (fast turn : Bool)
    (mask : Fin 4) (land : mode ≠ .swim) (bounded : v.bounded false) :
    let p := physics false mode fast false turn
    Change v.units (v.friction p mask).units p.adder mode mask := by
  have limits : let p := physics false mode fast false turn;
                -40 ≤ signedByte p.left ∧ signedByte p.left ≤ -24 ∧
                0 < signedByte p.right ∧ signedByte p.right ≤ 40 ∧
                (mode = .walk → signedByte p.right = 24) ∧ p.adder ≤ 456 := by
    cases mode <;> try contradiction
    all_goals cases fast <;> cases turn <;> decide
  generalize physics false mode fast false turn = p at *
  obtain ⟨left,negative,right,cap,walking,adder⟩ := limits
  simp only [Velocity.bounded,speedLimit,Bool.false_eq_true,↓reduceIte] at bounded
  have eq := fun add => v.adjust_exact p add (by omega) (by omega) (by omega) (by omega)
  have pos : 256 ≤ v.units → 0 < v.speed.val ∧ v.speed.val < 128 := by
    simp only [Velocity.units,signedByte]
    split <;> omega
  have atRest : v.units = 0 → v.speed.val = 0 := by
    simp only [Velocity.units,signedByte]
    split <;> omega
  have plus := eq true
  have minus := eq false
  simp only [Bool.false_eq_true,↓reduceIte,Velocity.units] at plus minus
  dsimp only [Velocity.friction]
  split
  · rename_i zero
    split
    · rename_i stopped
      have := show v.units < 256 by omega
      constructor <;> omega
    · by_cases h : 128 ≤ v.speed.val <;> simp only [h,decide_true,decide_false]
      · constructor <;> simp only [Velocity.units] at * <;> omega
      · constructor <;> simp only [Velocity.units] at * <;> omega
  · by_cases h : mask.val % 2 = 1 <;> simp only [h,decide_true,decide_false]
    · constructor <;> simp only [Velocity.units] at * <;> first | omega | (intro walk; have := walking walk; omega)
    · constructor <;> simp only [Velocity.units] at * <;> omega

end Speedrun.World11.Accel

#print axioms Speedrun.World11.Accel.friction_change
