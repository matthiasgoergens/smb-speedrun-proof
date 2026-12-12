import Speedrun.BonusWall

namespace Speedrun.World11.Bonus

/-- First left-foot contact during the initial descent. A side push
to the right cannot make the early leftward bound worse. -/
def retreat : Nat → Int
  | 0 => 24 * 256
  | k+1 => retreat k + 16 * ((-304 * ((k : Int)+1)) / 256)

def leftFoot (k : Nat) : Bool :=
  decide (retreat k < 13 * 256 ∧ (entry k).y / 256 % 16 < 5)

/-- The last X here is before the contact correction. The left
probe adds three pixels and the wall ends before pixel 16. -/
theorem left_contact (x : Nat → Int) (origin : x 0 = 24 * 256)
    (speed : ∀ i < k, x (i+1) ≥ x i + 16 * ((-304 * ((i : Int)+1)) / 256))
    (hit : x k + 3 * 256 < 16 * 256)
    (landing : (entry k).y / 256 % 16 < 5) :
    leftFoot k = true ∧ 18 ≤ k := by
  have bound : retreat k ≤ x k := by
    clear hit landing
    induction k with
    | zero => rw [origin]; decide
    | succ j ih =>
      have prev := ih (fun i hi => speed i (by omega))
      have dx := speed j (by omega)
      rw [retreat]
      omega
  have possible : leftFoot k = true := decide_eq_true ⟨by omega, landing⟩
  refine ⟨possible, ?_⟩
  by_cases early : k < 18
  · have table : (List.range 18).all (fun i => !leftFoot i) = true := by decide +kernel
    have := List.all_eq_true.mp table k (List.mem_range.mpr early)
    simp [possible] at this
  · omega

def level (k : Nat) : Int := (entry k).y / 4096 * 4096

/-- Allow the largest retained fraction on the snapped tile. The
first unsupported ground tick does not yet integrate gravity. -/
def offWall (k : Nat) : Nat → Vertical
  | 0 => ⟨level k + 255, 0⟩
  | 1 => ⟨level k + 255, 0⟩
  | i+2 => (offWall k (i+1)).step 40

/-- Long enough to pay for the loss of speed at each landing height.
The floor can take longer to reach. -/
def window (k : Nat) : Nat :=
  if k < 22 then 30 else if k < 26 then 20 else if k < 30 then 12 else 6

def detourX : Nat → Int
  | 0 => 15 * 256
  | i+1 => detourX i + 16 * min 24 ((407 + 304 * ((i : Int)+1)) / 256)

def verticalClear (k i : Nat) : Bool :=
  decide ((offWall k i).y < 176 * 256 ∧
    level k + (Jump.envelope .slow i).1 < 176 * 256 ∧
    level k + (Jump.envelope .medium i).1 < 176 * 256 ∧
    detourX i < 52 * 256)

def checkDetour (k : Nat) : Bool :=
  !leftFoot k ||
    ((List.range (window k)).all (verticalClear k) &&
      decide (k + window k ≤ 55 ∧ 0 < window k ∧
        detourX (window k) + 640 * (55 - (k : Int) - window k) < 65 * 256))

set_option maxRecDepth 4096 in
private theorem checked : (List.range 34).all checkDetour = true := by
  decide +kernel

/-- Up to the next possible landing, allow a full doubled running
adder on the first update and a doubled walking adder thereafter.
A left-wall correction can return X to 15. -/
def Rebuild (x v : Nat → Int) (k : Nat) : Prop :=
  x 0 ≤ 15 * 256 ∧ v 0 ≤ 255 ∧
  ∀ i < window k, verticalClear k i = true → x i < 52 * 256 →
    v (i+1) ≤ max 255 (v i) + (if i = 0 then 456 else 304) ∧
    x (i+1) ≤ max (15 * 256) (x i + 16 * max 0 (min 24 ((max 255 (v i) +
      (if i = 0 then 456 else 304)) / 256)))

private theorem rebuild_bound (moves : Rebuild x v k)
    (clear : ∀ i < window k, verticalClear k i = true)
    (hi : n ≤ window k) :
    x n ≤ detourX n ∧ 15 * 256 ≤ detourX n ∧
      v n ≤ (if n = 0 then 255 else 407 + 304 * (n : Int)) := by
  induction n with
  | zero => exact ⟨moves.1, by decide, moves.2.1⟩
  | succ i ih =>
    obtain ⟨pos, base, speed⟩ := ih (by omega)
    have ok := clear i (by omega)
    have left := (of_decide_eq_true ok).2.2.2
    have move := moves.2.2 i (by omega) ok (by omega)
    rw [detourX]
    by_cases zero : i = 0 <;> simp [zero] at move speed pos base ⊢ <;> omega

theorem platform_of_detour {n ticks : Nat} (early : k < 34) (contact : leftFoot k = true)
    (moves : Rebuild x v k)
    (cross : 173 * 256 ≤ x (window k) + 640 * (n : Int))
    (elapsed : k + window k + n ≤ ticks) : Platform ticks := by
  have certificate := List.all_eq_true.mp checked k (List.mem_range.mpr early)
  simp only [checkDetour, contact, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, decide_eq_true_eq] at certificate
  have bound := (rebuild_bound moves certificate.1 (Nat.le_refl _)).1
  let projected := x (window k) + 640 * (55 - (k : Int) - window k)
  refine .inr ⟨55, ticks - 55, projected, by decide, ?_, ?_, ?_⟩ <;>
    unfold projected at * <;> omega

end Speedrun.World11.Bonus

#print axioms Speedrun.World11.Bonus.platform_of_detour
