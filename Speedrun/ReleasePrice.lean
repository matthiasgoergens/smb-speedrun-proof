import Speedrun.SkidFlight
import Speedrun.MatchedRelease

namespace Speedrun.Warps.Skid
open Offsets Selector NES

/-- After the first move, allow one extra 40-unit gain for facing
Right. From move sixteen onwards allow it on every move. -/
private def ceiling (first : Int) (i : Nat) :=
  first + 40 + 416 * min (i : Int) 14 + 456 * max 0 ((i : Int)-14)

private theorem releaseSpeed (r : Recovery.Trace x b 21 v f)
    (low : 512 ≤ first) (high : first ≤ 695) (bound : v 1 ≤ first) (time : i < 21) :
    v (i+1) ≤ ceiling first i ∧
      (i < 15 → f (i+1) ≠ 1 → v (i+1) ≤ ceiling first i - 40) := by
  induction i with
  | zero => simp [ceiling]; omega
  | succ i ih =>
    obtain ⟨upper,away⟩ := ih (by omega)
    have step := r.step (i+1) time
    have := step.gain
    have := step.turn
    have := step.right
    clear ih
    unfold ceiling at *
    by_cases early : i < 14
    · rw [Int.min_eq_left (by omega),Int.max_eq_left (by omega)] at upper away
      rw [Int.min_eq_left (by omega),Int.max_eq_left (by omega)]
      omega
    · rw [Int.min_eq_right (by omega),Int.max_eq_right (by omega)] at upper
      rw [Int.min_eq_right (by omega),Int.max_eq_right (by omega)]
      omega

/-- When the eleventh move faces Right, its extra speed byte
costs at least one byte on move thirteen. -/
private def limit (right : Bool) (i : Nat) :=
  if i = 2 then 1527
  else if i = 10 ∧ ¬right then 4855
  else if i = 12 ∧ right then 5579
  else ceiling 695 i

private theorem price (r : Recovery.Trace x b 21 v f)
    (bound : v 1 ≤ 695) (away : f 3 ≠ 1) :
    lost x b + 7184 ≤ lost x (b+21) := by
  let right := decide (f 11 = 1)
  have upper {i : Nat} (hi : i < 21) := releaseSpeed r (by decide : 512 ≤ (695 : Int)) (by decide) bound hi
  have cost : deficit (limit right) 21 = 7184 := by cases right <;> decide
  rw [← cost]
  apply charge
  intro i time
  have h := upper time
  have move := r.move i time
  unfold limit
  simp only [right,decide_eq_true_eq]
  split
  · subst i
    have := h.2 (by decide) away
    rw [show ceiling 695 2 = 1567 by decide] at *
    omega
  split
  · rename_i slot
    obtain ⟨rfl,face⟩ := slot
    have := h.2 (by decide) face
    rw [show ceiling 695 10 = 4895 by decide] at *
    omega
  split
  · rename_i slot
    obtain ⟨rfl,face⟩ := slot
    have pre : v 11 ≤ 4895 := (upper (i := 10) (by decide)).1
    have := (r.step 11 (by decide)).right
    have := (r.step 11 (by decide)).gain
    have := (r.step 12 (by decide)).gain
    simp only [Nat.reduceAdd] at *
    omega
  unfold ceiling at *
  omega

/-- The middle schedule row has at most 7,168 subpixels of recovery
budget. Facing away on move three follows from FlightFive. -/
theorem narrowRelease (r : Recovery.Trace x 213 21 v f)
    (candidate : FourTwo.Contender x 199 213) (release : x 213 ≤ 121872)
    (away : f 3 ≠ 1) : 696 ≤ v 1 ∧ 240 ≤ v 0 := by
  have endpt := candidate.2.1
  have gain : v 1 ≤ max (v 0) 0 + 456 := (r.step 0 (by decide)).gain
  by_cases slow : v 1 ≤ 695
  · have h := price r slow away
    unfold lost at h endpt
    omega
  omega

/-- At release the saved magnitude may be stale. Record its actual
value at the selector, without imposing consistency with velocity. -/
def AirSelection (rom : ROM) (saved : Byte) (w : Int) :=
  ∃ (entry : CPU) (out : RAM) (s : CPU) (reg : Byte) (buttons : Fin 4),
    entry.ram 0x74e ≠ 0 ∧ entry.ram 0x1d ≠ 0 ∧ entry.ram 0x700 = saved ∧
    (∀ post, check rom post 48 0xb51c entry = post out) ∧
    limits s.ram = limits out ∧
    0 ≤ (velocity s.ram).units ∧ (velocity s.ram).units ≤ 255 ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    motion rom true s reg (fun r _ ↦ decide ((velocity r).units = w)) = true

theorem AirSelection.high (movement : MotionCode rom) (select : Selector.Selector rom)
    (h : AirSelection rom saved w) (fast : 672 ≤ w) : 25 ≤ saved := by
  apply Classical.byContradiction
  intro small
  obtain ⟨entry,out,s,reg,buttons,land,air,rfl,seen,table,lo,hi,filter,observed⟩ := h
  have proof := select entry.ram entry.a entry.y entry.zero entry.carry entry.negative land
    false _ _ _ _ _ _ _ (by rw [ite_eq_left (bne_iff_ne.mpr air),decide_eq_false small]) rfl rfl rfl rfl rfl rfl rfl
  rw [seen] at proof
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq] at proof
  obtain ⟨_,left,right,low,high⟩ := proof
  have bounds : -48 ≤ signedByte (limits s.ram).left ∧ signedByte (limits s.ram).left < 0 ∧
      0 < signedByte (limits s.ram).right ∧ signedByte (limits s.ram).right ≤ 48 ∧
      (limits s.ram).adder ≤ 416 := by
    rw [table]
    simp only [limits,left,right,low,high,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals repeat' split
    all_goals decide
  have := releaseCap movement s reg buttons lo hi filter observed (by decide : (416 : Nat) ≤ 416) bounds
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.narrowRelease
#print axioms Speedrun.Warps.Skid.AirSelection.high
