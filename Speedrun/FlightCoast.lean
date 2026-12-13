import Speedrun.SkidFlight

namespace Speedrun.Warps.Skid
open Offsets

/-- If move seven fails to beat the away-facing limit on move six,
the ordinary recovery bound applies one move behind from then on. -/
private theorem delayedSpeed (r : Recovery.Trace x b 21 v f) (coast : v 7 ≤ 2791)
    (lo : 6 ≤ i) (hi : i < 21) :
    v (i+1) ≤ Recovery.limit (i-1) ∧
      (i ≤ 15 → f (i+1) ≠ 1 → v (i+1) ≤ Recovery.limit (i-1) - 40) := by
  induction lo with
  | refl =>
    change v 7 ≤ 2831 ∧ (6 ≤ 15 → f 7 ≠ 1 → v 7 ≤ 2831 - 40)
    omega
  | @step i time ih =>
    obtain ⟨upper,other⟩ := ih (by omega)
    have step := r.step (i+1) (by omega)
    have := step.gain
    have := step.turn
    have := step.right
    change 6 ≤ i at time
    clear ih
    rw [Nat.succ_eq_add_one]
    unfold Recovery.limit at *
    by_cases early : i < 15
    · rw [Int.min_eq_right (by omega),Int.max_eq_left (by omega)] at upper other
      rw [Int.min_eq_right (by omega),Int.max_eq_left (by omega)]
      omega
    · rw [Int.min_eq_left (by omega),Int.max_eq_right (by omega)] at upper
      rw [Int.min_eq_left (by omega),Int.max_eq_right (by omega)]
      omega

private def coastLimit (i : Nat) : Int :=
  if i < 6 then 295 + 416*((i : Int)+1) else Recovery.limit (i-1)

theorem seventhCoast (r : Recovery.Trace x b 21 v f)
    (away : ∀ i, 1 ≤ i → i ≤ 6 → f i ≠ 1) (coast : v 7 ≤ 2791) :
    x (b+15) - x b ≤ 3072 ∧ lost x b + 7520 ≤ lost x (b+21) := by
  have win (k : Nat) (len : k ≤ 21) : Window x b k coastLimit := by
    intro i time
    have speed : v (i+1) ≤ coastLimit i := by
      unfold coastLimit
      split
      · have := (r.early (i := i+1) (by omega) (by omega)).2 (away _ (by omega) (by omega))
        omega
      · exact (delayedSpeed r coast (by omega) (by omega)).1
    have := r.move i (by omega)
    have all : ∀ j : Fin 21, 0 ≤ coastLimit j.val ∧ coastLimit j.val < 10496 := by decide
    have bound : 0 ≤ coastLimit i ∧ coastLimit i < 10496 := all ⟨i,by omega⟩
    omega
  have lead := charge (win 15 (by decide))
  have cost := charge (win 21 (by decide))
  rw [show deficit coastLimit 15 = 6528 by decide] at lead
  rw [show deficit coastLimit 21 = 7520 by decide] at cost
  unfold lost at *
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.seventhCoast
