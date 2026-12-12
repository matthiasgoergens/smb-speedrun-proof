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
    (-speedLimit pal) ≤ signedByte p.left ∧ signedByte p.left ≤ 0 ∧
    0 ≤ signedByte p.right ∧ signedByte p.right ≤ speedLimit pal ∧
    p.adder < 1024 := by
  cases pal <;> cases mode <;> cases fast <;> cases intro <;> cases turn <;> decide

private def wrap (n : Int) : Fin 256 := ⟨(n % 256).toNat, by omega⟩

/-- CMP followed by BMI tests bit 7 of a wrapping subtraction. -/
private def difference (a b : Fin 256) : Nat :=
  (wrap ((a.val : Int) - b.val)).val

/-- Two-byte ADC or SBC at $b5de or $b5fc. Clamping keeps the new
low byte, even if the high byte was replaced by a table entry. -/
def Velocity.adjust (v : Velocity) (p : Physics) (add : Bool) : Velocity :=
  let low := (v.force.val : Int) + (if add then 1 else -1) * (p.adder % 256 : Nat)
  let high := (v.speed.val : Int) + (if add then 1 else -1) * (p.adder / 256 : Nat)
    + low / 256
  let raw := wrap high
  let speed := if add then
      if 128 ≤ difference raw p.right then raw else p.right
    else
      if 128 ≤ difference raw p.left then p.left else raw
  ⟨speed, wrap low⟩

/-- Input is A after AND $0490. If both directions survive, LSR sets C. -/
def Velocity.friction (v : Velocity) (p : Physics) (masked : Fin 4) : Velocity :=
  if masked.val = 0 then
    if v.speed.val = 0 then v else v.adjust p (128 ≤ v.speed.val)
  else v.adjust p (masked.val % 2 = 1)

private theorem high_bound (b limit : Fin 256) (d cap : Int)
    (range : -cap ≤ signedByte b ∧ signedByte b ≤ cap)
    (size : cap ≤ 48) (add : Bool)
    (step : if add then 0 ≤ d ∧ d ≤ 4 else -4 ≤ d ∧ d ≤ 0)
    (table : if add then 0 ≤ signedByte limit ∧ signedByte limit ≤ cap
      else -cap ≤ signedByte limit ∧ signedByte limit ≤ 0) :
    let raw := wrap ((b.val : Int) + d)
    let out := if add then (if 128 ≤ difference raw limit then raw else limit)
      else (if 128 ≤ difference raw limit then limit else raw)
    (-cap) ≤ signedByte out ∧ signedByte out ≤ cap := by
  cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
  all_goals split <;> simp only [difference, signedByte, wrap] at * <;> omega

theorem Velocity.adjust_bounded (v : Velocity) (pal : Bool) (mode : Pace)
    (fast intro turn add : Bool) (h : v.bounded pal) :
    (v.adjust (physics pal mode fast intro turn) add).bounded pal := by
  have size : speedLimit pal ≤ 48 := by cases pal <;> decide
  have limits := physics_limits pal mode fast intro turn
  generalize physics pal mode fast intro turn = p at *
  obtain ⟨l₁, l₂, r₁, r₂, a⟩ := limits
  cases add
  · have bound := high_bound v.speed p.left
      (-(p.adder / 256 : Nat) + ((v.force.val : Int) - (p.adder % 256 : Nat)) / 256)
      _ h size false (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) ⟨l₁, l₂⟩
    simpa [bounded, adjust, Int.sub_eq_add_neg, Int.add_assoc] using bound
  · have bound := high_bound v.speed p.right
      ((p.adder / 256 : Nat) + ((v.force.val : Int) + (p.adder % 256 : Nat)) / 256)
      _ h size true (by simp only [↓reduceIte]; omega) ⟨r₁, r₂⟩
    simpa [bounded, adjust, Int.add_assoc] using bound

theorem Velocity.friction_bounded (v : Velocity) (pal : Bool) (mode : Pace)
    (fast intro turn : Bool) (masked : Fin 4) (h : v.bounded pal) :
    (v.friction (physics pal mode fast intro turn) masked).bounded pal := by
  unfold friction
  repeat' split
  all_goals first | exact h | exact v.adjust_bounded pal mode fast intro turn _ h

end Speedrun.NES

#print axioms Speedrun.NES.Velocity.friction_bounded

namespace Speedrun.NES

def Velocity.units (v : Velocity) : Int :=
  256 * signedByte v.speed + v.force.val

private theorem adjust_gain (v : Velocity) (p : Physics) (add : Bool)
    (h : v.bounded false)
    (left : -40 ≤ signedByte p.left ∧ signedByte p.left < 0)
    (right : 0 ≤ signedByte p.right ∧ signedByte p.right ≤ 40)
    (adder : p.adder ≤ 456) :
    (v.adjust p add).units ≤ max 0 v.units + 456 := by
  cases add <;> simp only [Velocity.adjust, Velocity.units, Bool.false_eq_true, ↓reduceIte,
    Int.one_mul, Int.neg_mul]
  all_goals split <;>
    simp only [Velocity.bounded, speedLimit, Bool.false_eq_true, ↓reduceIte,
      difference, signedByte, wrap] at * <;> omega

theorem Velocity.friction_gain (v : Velocity) (mode : Pace) (fast intro turn : Bool)
    (masked : Fin 4) (h : v.bounded false) :
    (v.friction (physics false mode fast intro turn) masked).units ≤ max 0 v.units + 456 := by
  have limits :
      let p := physics false mode fast intro turn
      (-40 ≤ signedByte p.left ∧ signedByte p.left < 0) ∧
      (0 ≤ signedByte p.right ∧ signedByte p.right ≤ 40) ∧ p.adder ≤ 456 := by
    cases mode <;> cases fast <;> cases intro <;> cases turn <;> decide
  obtain ⟨left, right, adder⟩ := limits
  unfold friction
  repeat' split
  · omega
  all_goals exact adjust_gain v _ _ h left right adder

end Speedrun.NES
