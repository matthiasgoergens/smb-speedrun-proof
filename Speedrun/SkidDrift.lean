import Speedrun.SkidReset
import Speedrun.RecoveryPairs

namespace Speedrun.Warps.Skid
open Offsets

/-- Shortfall from one pixel per drift tick, excluding the impact. -/
def slip (x : Nat → Int) (a b : Nat) : Int :=
  256*((b : Int)-a-1) - (x b - x (a+1))

private def ramp (i : Nat) : Int :=
  135 + 416*min (i : Int) 16 + 456*max 0 ((i : Int)-16)

/-- A doubled run gain can buy one more speed byte on moves 4,
9 or 12. Charge the following loss on moves 5, 11 or 13. A fast
right-facing first move pays for its extra byte on move 3. -/
private def allowance (first four nine twelve : Bool) (i : Nat) : Int :=
  let j := i+1
  if j = 1 then (if first then 711 else 511)
  else if j = 3 ∧ first then 1167
  else if j = 4 ∧ ¬four then 1759
  else if j = 5 ∧ four then 2027
  else if j = 9 ∧ ¬nine then 3839
  else if j = 11 ∧ nine then 4563
  else if j = 12 ∧ ¬twelve then 5087
  else if j = 13 ∧ twelve then 5355
  else ramp j

private theorem bounded (r : Recovery.Trace x b 21 v f)
    (turn : 256 ≤ v 1 → f 1 = 1 → f 2 ≠ 1 → v 2 ≤ 255)
    (slow : 512 ≤ v 1 → f 1 = 1) :
    ∀ i, 2 ≤ i → i ≤ 21 → v i ≤ ramp i ∧
      (i ≤ 16 → f i ≠ 1 → v i ≤ ramp i - 40) := by
  intro i lo
  induction lo with
  | refl =>
    intro _
    have := r.start
    have := (r.step 0 (by decide)).gain
    have step := r.step 1 (by decide)
    have := step.gain
    have := step.turn
    have := step.right
    simp only [Nat.reduceAdd] at *
    rw [show ramp 2 = 967 by decide]
    omega
  | @step i hi ih =>
    intro time
    obtain ⟨upper,away⟩ := ih (by omega)
    have step := r.step i (by omega)
    have := step.gain
    have := step.turn
    have := step.right
    change v (i+1) ≤ ramp (i+1) ∧ (i+1 ≤ 16 → f (i+1) ≠ 1 → v (i+1) ≤ ramp (i+1) - 40)
    unfold ramp at *
    simp only [Int.natCast_add, Int.natCast_one] at *
    by_cases early : i < 16
    · rw [Int.min_eq_left (by omega),Int.max_eq_left (by omega)] at upper away
      rw [Int.min_eq_left (by omega),Int.max_eq_left (by omega)]
      change 2 ≤ i at hi
      clear ih
      omega
    · rw [Int.min_eq_right (by omega),Int.max_eq_right (by omega)] at upper
      rw [Int.min_eq_right (by omega),Int.max_eq_right (by omega)]
      omega

theorem slowRelease (r : Recovery.Trace x b 21 v f)
    (turn : 256 ≤ v 1 → f 1 = 1 → f 2 ≠ 1 → v 2 ≤ 255)
    (slow : 512 ≤ v 1 → f 1 = 1) :
    x (b+15) - x b ≤ 3072 ∧ lost x b + 7440 ≤ lost x (b+21) := by
  let limit := allowance (decide (512 ≤ v 1)) (decide (f 4 = 1))
    (decide (f 9 = 1)) (decide (f 12 = 1))
  have upper := bounded r turn slow
  have right (i : Nat) (lo : 2 ≤ i) (hi : i ≤ 15) (face : f i = 1) :
      v (i+1) ≤ ramp i + 228 := by
    have := (upper i lo (by omega)).1
    have step := r.step i (by omega)
    have := step.gain
    have := step.right
    unfold ramp at *
    omega
  have speed (i : Nat) (time : i < 21) : v (i+1) ≤ limit i := by
    simp only [limit,allowance,decide_eq_true_eq]
    have first := (r.step 0 (by decide)).gain
    have := r.start
    simp only [Nat.reduceAdd] at first
    split
    · rename_i eq
      rw [eq]
      split <;> omega
    have h := upper (i+1) (by omega) time
    split
    · rename_i eq
      rw [eq.1]
      have := slow eq.2
      have := (r.step 1 (by decide)).right
      have := (r.step 2 (by decide)).right
      have := (r.step 2 (by decide)).gain
      simp only [Nat.reduceAdd] at *
      omega
    split
    · rename_i eq
      rw [eq.1] at h ⊢
      exact h.2 (by decide) eq.2
    split
    · rename_i eq
      rw [eq.1]
      exact right 4 (by decide) (by decide) eq.2
    split
    · rename_i eq
      rw [eq.1] at h ⊢
      exact h.2 (by decide) eq.2
    split
    · rename_i eq
      rw [eq.1]
      have z : v 10 ≤ 4107 := right 9 (by decide) (by decide) eq.2
      have := (r.step 10 (by decide)).gain
      simp only [Nat.reduceAdd] at *
      omega
    split
    · rename_i eq
      rw [eq.1] at h ⊢
      exact h.2 (by decide) eq.2
    split
    · rename_i eq
      rw [eq.1]
      exact right 12 (by decide) (by decide) eq.2
    exact h.1
  have all : ∀ a b c d : Bool, let g := allowance a b c d
      (∀ j : Fin 21, 0 ≤ g j.val ∧ g j.val < 10496) ∧
      deficit g 15 = 6528 ∧ 7440 ≤ deficit g 21 := by decide +kernel
  have costs : (∀ j : Fin 21, 0 ≤ limit j.val ∧ limit j.val < 10496) ∧
      deficit limit 15 = 6528 ∧ 7440 ≤ deficit limit 21 := all _ _ _ _
  have win (k : Nat) (len : k ≤ 21) : Window x b k limit := by
    intro i hi
    have := speed i (by omega)
    have := r.move i (by omega)
    have bound : 0 ≤ limit i ∧ limit i < 10496 := costs.1 ⟨i,by omega⟩
    omega
  have := charge (win 15 (by decide))
  have := charge (win 21 (by decide))
  unfold lost at *
  omega

/-- Losing four pixels forces an immediate fast move facing away. -/
theorem immediate (r : Recovery.Trace x b 21 v f)
    (turn : 256 ≤ v 1 → f 1 = 1 → f 2 ≠ 1 → v 2 ≤ 255)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (drift : 1024 ≤ slip x a b) : 512 ≤ v 1 ∧ f 1 ≠ 1 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨gain,loss⟩ := slowRelease r turn (by omega)
  have budget := candidate.budget opening
  obtain ⟨hit,_,_,_,_,_,rise,_⟩ := candidate.1
  unfold slip at drift
  unfold lost at loss budget
  omega

def Schedule (x : Nat → Int) (a b : Nat) :=
  slip x a b ≤ 1231 ∧ 640*((b-a-1 : Nat) : Int) ≤ x b - x (a+1) + 6048 ∧
  (466*256 ≤ x (a+1) → x (a+1) < 469*256 →
    199 ≤ a ∧ a ≤ 204 ∧ 208 ≤ b ∧ b ≤ 216 ∧ 121392 ≤ x b ∧ x b ≤ 123903 ∧
    (1024 ≤ slip x a b →
      (a = 199 ∧ b = 212 ∧ 119344 ≤ x (a+1) ∧ x (a+1) ≤ 119551 ∧ 121392 ≤ x b ∧ x b ≤ 121599) ∨
      (a = 199 ∧ b = 213 ∧ 119536 ≤ x (a+1) ∧ x (a+1) ≤ 119568 ∧ 121840 ≤ x b ∧ x b ≤ 121872) ∨
      (a = 200 ∧ b = 213 ∧ 119792 ≤ x (a+1) ∧ x (a+1) ≤ 120063 ∧ 121840 ≤ x b ∧ x b ≤ 122111)))

theorem schedule (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s) :
    Schedule x a b := by
  have pre := candidate.2.2 s opening
  have post := candidate.2.1
  obtain ⟨hit,pushes,duration,_,_,_,rise,_,v,f,r,_⟩ := candidate.1
  obtain ⟨gain,loss⟩ := pairedRecovery r
  unfold lost at pre post loss
  have last : 640*(b : Int) - x b ≤ 14480 := by omega
  have first : x (a+1) ≤ 640*(a : Int)-7792 := by omega
  unfold Schedule slip
  have time : b-a-1 ≤ 15 := by omega
  refine ⟨?_,by omega,?_⟩
  · by_cases short : b-a-1 ≤ 12 <;> omega
  intro lo hi
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro drift
  have cases : (a = 199 ∧ b = 212) ∨ (a = 199 ∧ b = 213) ∨ (a = 200 ∧ b = 213) := by
    omega
  rcases cases with h | h | h
  · left
    omega
  · right
    left
    omega
  · right
    right
    omega

/-- A prefix that misses the camera threshold and accumulates too
much slip cannot be rescued by further one-pixel pushes. The cap
is local to the remaining drift, ending before recovery starts. -/
theorem missedWindow (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (early : ∀ j, 8 ≤ j → j < k → x (a+1+j) - x (a+1) ≤ 1808)
    (behind : 1232 ≤ slip x a (a+1+k)) :
    ∃ i, a+1+k ≤ i ∧ i < b ∧ x i + 256 < x (i+1) := by
  have bound := (schedule candidate opening).1
  obtain ⟨_,_,len,_,gain,_⟩ := candidate.1
  have late : a+1+k ≤ b := by
    by_cases short : b-a-1 < k
    · have h := early (b-a-1) len short
      rw [show a+1+(b-a-1) = b by omega] at h
      omega
    omega
  apply Classical.byContradiction
  intro none
  suffices h : ∀ j, a+1+k ≤ j → j ≤ b → 1232 ≤ slip x a j by
    have := h b late (by omega)
    omega
  intro j lo
  induction lo with
  | refl => exact fun _ ↦ behind
  | @step i hi ih =>
    intro stop
    have prev := ih (by omega)
    have step : x (i+1) ≤ x i + 256 := by
      exact Int.le_of_not_gt fun h ↦ none ⟨i,hi,by omega,h⟩
    change 1232 ≤ slip x a (i+1)
    unfold slip at prev ⊢
    omega

/-- A fixed prefix can also spend almost the entire absolute loss
budget. Even one more tick then requires a large horizontal gain. -/
theorem lateGain (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (early : ∀ j, 8 ≤ j → j < k → x (a+1+j) - x (a+1) ≤ 1808)
    (behind : 1232 ≤ slip x a (a+1+k)) (spent : 14240 ≤ lost x (a+1+k)) :
    ∃ i, a+1+k ≤ i ∧ i < b ∧ x i + 400 ≤ x (i+1) := by
  obtain ⟨_,lo,hi,_⟩ := missedWindow candidate opening early behind
  have post := candidate.2.1
  obtain ⟨_,_,_,_,_,_,_,_,v,f,r,_⟩ := candidate.1
  have loss := (pairedRecovery r).2
  apply Classical.byContradiction
  intro none
  suffices h : ∀ j, a+1+k ≤ j → j ≤ b →
      14240 + 241*((j : Int)-↑(a+1+k)) ≤ lost x j by
    have := h b (by omega) (by omega)
    omega
  intro j start
  induction start with
  | refl => simpa using fun _ : a+1+k ≤ b ↦ spent
  | @step i bound ih =>
    intro stop
    have prev := ih (by omega)
    have step : x (i+1) < x i + 400 := by
      exact Int.lt_of_not_ge fun h ↦ none ⟨i,bound,by omega,h⟩
    rw [Nat.succ_eq_add_one]
    unfold lost at prev ⊢
    omega

/-- Only five measured positions are needed. All later inputs and
positions are quantified subject to the contender hypotheses. -/
theorem prefix212 (candidate : FourTwo.Contender x 200 b) (opening : Drop.Opening x s)
    (impact : x 201 = 119920) (eight : x 209 = 121184) (nine : x 210 = 121440)
    (ten : x 211 = 121696) (eleven : x 212 = 121440) :
    ∃ i, 212 ≤ i ∧ i < b ∧ x i + 400 ≤ x (i+1) := by
  apply lateGain (k := 11) candidate opening
  · intro j lo hi
    have cases : j = 8 ∨ j = 9 ∨ j = 10 := by omega
    rcases cases with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;> omega
  · unfold slip
    simp only [Nat.reduceAdd]
    omega
  · unfold lost
    simp only [Nat.reduceAdd]
    omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.prefix212
#print axioms Speedrun.Warps.Skid.lateGain
#print axioms Speedrun.Warps.Skid.missedWindow
#print axioms Speedrun.Warps.Skid.schedule
#print axioms Speedrun.Warps.Skid.immediate
#print axioms Speedrun.Warps.Skid.slowRelease
