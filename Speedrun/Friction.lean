import Speedrun.HorizontalBytes

namespace Speedrun.NES

def speedLimit (pal : Bool) : Int := if pal then 48 else 40

structure Velocity where
  speed : Fin 256
  force : Fin 256

def Velocity.bounded (v : Velocity) (pal : Bool) : Prop :=
  -speedLimit pal ≤ signedByte v.speed ∧ signedByte v.speed ≤ speedLimit pal

structure Physics where
  left : Fin 256
  right : Fin 256
  adder : Nat

inductive Pace where
  | run | walk | swim
  deriving DecidableEq

/-- Table selection after the branches at $b51c. The run path always
uses index zero for friction. The other paths choose index one or two.
Fast includes either RunningSpeed or the absolute speed threshold. -/
def physics (pal : Bool) (mode : Pace) (fast intro turn : Bool) : Physics :=
  let maximum : Fin 256 := match mode with
    | .run => if pal then 48 else 40
    | .walk => if pal then 28 else 24
    | .swim => if pal then 19 else 16
  let right := if intro then (if pal then 14 else 12) else maximum
  let base : Nat := if pal then
      if mode = .run then 448 else if fast then 384 else 256
    else
      if mode = .run then 228 else if fast then 208 else 152
  ⟨-maximum, right, if turn then 2 * base else base⟩

theorem physics_limits (pal : Bool) (mode : Pace) (fast intro turn : Bool) :
    let p := physics pal mode fast intro turn
    (-speedLimit pal) ≤ signedByte p.left ∧ signedByte p.left < 0 ∧
    0 < signedByte p.right ∧ signedByte p.right ≤ speedLimit pal ∧
    p.adder < 1024 := by
  cases pal <;> cases mode <;> cases fast <;> cases intro <;> cases turn <;> decide

def Velocity.wrap (n : Int) : Fin 256 := ⟨(n % 256).toNat, by omega⟩

/-- CMP followed by BMI tests bit 7 of a wrapping subtraction. -/
def Velocity.difference (a b : Fin 256) : Nat :=
  (Velocity.wrap ((a.val : Int) - b.val)).val

/-- Two-byte ADC or SBC at $b5de or $b5fc. Clamping keeps the new
low byte, even if the high byte was replaced by a table entry. -/
def Velocity.adjust (v : Velocity) (p : Physics) (add : Bool) : Velocity :=
  let low := (v.force.val : Int) + (if add then 1 else -1) * (p.adder % 256 : Nat)
  let high := (v.speed.val : Int) + (if add then 1 else -1) * (p.adder / 256 : Nat)
    + low / 256
  let raw := Velocity.wrap high
  let speed := if add then
      if 128 ≤ Velocity.difference raw p.right then raw else p.right
    else
      if 128 ≤ Velocity.difference raw p.left then p.left else raw
  ⟨speed, Velocity.wrap low⟩

/-- Input is A after AND $0490. If both directions survive, LSR sets C. -/
def Velocity.friction (v : Velocity) (p : Physics) (masked : Fin 4) : Velocity :=
  if masked.val = 0 then
    if v.speed.val = 0 then v else v.adjust p (128 ≤ v.speed.val)
  else v.adjust p (masked.val % 2 = 1)

def Velocity.units (v : Velocity) : Int :=
  256 * signedByte v.speed + v.force.val

/-- Show exactly how a saturated step retains the low byte. -/
theorem Velocity.adjust_exact (v : Velocity) (p : Physics) (add : Bool)
    (range : -48 ≤ signedByte v.speed ∧ signedByte v.speed ≤ 48)
    (left : -48 ≤ signedByte p.left ∧ signedByte p.left < 0)
    (right : 0 < signedByte p.right ∧ signedByte p.right ≤ 48)
    (adder : p.adder < 1024) :
    let raw := v.units + (if add then (p.adder : Int) else -(p.adder : Int))
    let clipped := if add then min (raw / 256) (signedByte p.right)
      else max (raw / 256) (signedByte p.left)
    signedByte (v.adjust p add).speed = clipped ∧
      ((v.adjust p add).force.val : Int) = raw % 256 := by
  cases add <;> simp only [adjust, units, Bool.false_eq_true, ↓reduceIte,
    Int.one_mul, Int.neg_mul]
  all_goals split <;>
    simp only [Velocity.difference, signedByte, Velocity.wrap] at * <;> omega

theorem Velocity.adjust_bounded (v : Velocity) (pal : Bool) (mode : Pace)
    (fast intro turn add : Bool) (h : v.bounded pal) :
    (v.adjust (physics pal mode fast intro turn) add).bounded pal := by
  have size : speedLimit pal ≤ 48 := by cases pal <;> decide
  have limits := physics_limits pal mode fast intro turn
  generalize physics pal mode fast intro turn = p at *
  obtain ⟨l₁, l₂, r₁, r₂, a⟩ := limits
  unfold bounded at *
  have eq := v.adjust_exact p add (by omega) (by omega) (by omega) a
  cases add <;> simp only [units, Bool.false_eq_true, ↓reduceIte] at eq <;> omega

theorem Velocity.friction_bounded (v : Velocity) (pal : Bool) (mode : Pace)
    (fast intro turn : Bool) (masked : Fin 4) (h : v.bounded pal) :
    (v.friction (physics pal mode fast intro turn) masked).bounded pal := by
  unfold friction
  repeat' split
  all_goals first | exact h | exact v.adjust_bounded pal mode fast intro turn _ h

private theorem adjust_gain (v : Velocity) (p : Physics) (add : Bool)
    (h : v.bounded false)
    (left : -40 ≤ signedByte p.left ∧ signedByte p.left < 0)
    (right : 0 < signedByte p.right ∧ signedByte p.right ≤ 40)
    (adder : p.adder ≤ 456) :
    (v.adjust p add).units ≤ max 0 v.units + 456 := by
  simp only [Velocity.bounded, speedLimit, Bool.false_eq_true, ↓reduceIte] at h
  have eq := v.adjust_exact p add (by omega) (by omega) (by omega) (by omega)
  unfold Velocity.units
  cases add <;> simp only [Velocity.units, Bool.false_eq_true, ↓reduceIte] at eq <;> omega

private theorem ntsc_limits (mode : Pace) (fast intro turn : Bool) :
      let p := physics false mode fast intro turn
      (-40 ≤ signedByte p.left ∧ signedByte p.left < 0) ∧
      (0 < signedByte p.right ∧ signedByte p.right ≤ 40) ∧ p.adder ≤ 456 := by
  cases mode <;> cases fast <;> cases intro <;> cases turn <;> decide

theorem Velocity.friction_gain (v : Velocity) (mode : Pace) (fast intro turn : Bool)
    (masked : Fin 4) (h : v.bounded false) :
    (v.friction (physics false mode fast intro turn) masked).units ≤ max 0 v.units + 456 := by
  obtain ⟨left, right, adder⟩ := ntsc_limits mode fast intro turn
  unfold friction
  repeat' split
  · omega
  all_goals exact adjust_gain v _ _ h left right adder

/-- Braking from nonnegative velocity cannot overshoot by more than
two speed units. From integer speed zero, masking Left prevents
overshoot entirely. -/
theorem Velocity.friction_brake (v : Velocity) (mode : Pace) (fast intro turn : Bool)
    (masked : Fin 4) (h : v.bounded false) (forward : 0 ≤ v.units) :
    let d := signedByte (v.friction (physics false mode fast intro turn) masked).speed;
    -2 ≤ d ∧ (v.units ≤ 255 → masked.val < 2 → 0 ≤ d) := by
  obtain ⟨left, right, adder⟩ := ntsc_limits mode fast intro turn
  generalize physics false mode fast intro turn = p at *
  simp only [bounded, speedLimit, Bool.false_eq_true, ↓reduceIte] at h
  have eq := fun add => (v.adjust_exact p add (by omega) (by omega) (by omega) (by omega)).1
  have zero : v.units ≤ 255 → v.speed.val = 0 := by
    simp only [units, signedByte] at forward ⊢
    split at forward <;> split <;> omega
  have raw : 0 ≤ signedByte v.speed := by unfold units at forward; omega
  dsimp only [friction]
  split
  · split
    · omega
    · rw [eq]
      split <;> omega
  · rw [eq]
    by_cases bit : masked.val % 2 = 1 <;> simp [bit] <;> omega

end Speedrun.NES

#print axioms Speedrun.NES.Velocity.adjust_exact
#print axioms Speedrun.NES.Velocity.friction_bounded
#print axioms Speedrun.NES.Velocity.friction_gain
#print axioms Speedrun.NES.Velocity.friction_brake
