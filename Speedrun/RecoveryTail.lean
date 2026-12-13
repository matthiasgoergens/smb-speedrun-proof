import Speedrun.WalkCap

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- Five motion calls spanning the first opportunity to cross the
walking cap. Allow arbitrary recovery steps after move nineteen. -/
def TailCalls (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int)
    (f : Nat → Nat) (air : Nat → Bool) :=
  ∀ i, 14 ≤ i → i < 19 →
    Call rom i (x (b+i)) (x (b+i+1)) (v i) (v (i+1)) (f i) (f (i+1)) (air i)

private def tailLimit (right : Bool) (i : Nat) : Int :=
  if right then
    if i < 3 then 6855 + 228*(i : Int) else 7615 + 456*((i : Int)-3)
  else 6423 + 456*(i : Int)

private theorem stepAt (code : MotionCode rom) (r : Recovery.Trace x b n v f) (len : 19 ≤ n)
    (j : Nat) (hi : j < 19)
    (call : Call rom j (x (b+j)) (x (b+j+1)) (v j) (v (j+1)) (f j) (f (j+1)) fly) :
      (f j = 1 → v (j+1) ≤ max 711 (v j + 228)) ∧
      (f (j+1) ≠ 1 → v j < 6400 → v (j+1) ≤ 6399) ∧
      (f j = 1 → f (j+1) ≠ 1 → v (j+1) ≤ max 6399 (v j - 152)) := by
  by_cases pos : 256 ≤ v j
  · obtain ⟨right,cap,turn⟩ := call.walkTurn code pos
    exact ⟨fun face ↦ by have := right face; omega,
        fun away low ↦ cap low (.inl away),
        fun face away ↦ by have := turn face away; omega⟩
  have := (r.step j (by omega)).gain
  omega

theorem TailCalls.step (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : TailCalls rom x b v f air) (j : Nat) (lo : 14 ≤ j) (hi : j < 19) :
      (f j = 1 → v (j+1) ≤ max 711 (v j + 228)) ∧
      (f (j+1) ≠ 1 → v j < 6400 → v (j+1) ≤ 6399) ∧
      (f j = 1 → f (j+1) ≠ 1 → v (j+1) ≤ max 6399 (v j - 152)) :=
  stepAt code r (by decide) j hi (calls j lo hi)

/-- If move fifteen crosses the walking cap facing away, inspect
that crossing. Otherwise inspect the following acceleration. -/
def crossingIndex (v : Nat → Int) (f : Nat → Nat) : Nat :=
  if 6400 ≤ v 15 ∧ f 15 ≠ 1 then 14 else 15

def SelectedCalls (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int)
    (f : Nat → Nat) (air : Nat → Bool) (k : Nat) :=
  ∀ j, j < k → (j = crossingIndex v f ∨ (16 ≤ j ∧ f 16 = 1)) →
    Call rom j (x (b+j)) (x (b+j+1)) (v j) (v (j+1)) (f j) (f (j+1)) (air j)

theorem TailCalls.selected (calls : TailCalls rom x b v f air) :
    SelectedCalls rom x b v f air 19 := by
  intro j hi take
  unfold crossingIndex at take
  exact calls j (by split at take <;> omega) hi

theorem SelectedCalls.sixteen (code : MotionCode rom) (r : Recovery.Trace x b n v f)
    (len : 19 ≤ n) (calls : SelectedCalls rom x b v f air k) (endpt : 16 ≤ k) :
    v 16 ≤ 6855 ∧ (f 16 ≠ 1 → v 16 ≤ 6423) := by
  have cap : v 15 ≤ 6575 := (r.early (i := 15) (by omega) (by omega)).1
  by_cases bad : 6400 ≤ v 15 ∧ f 15 ≠ 1
  · have upper : v 14 ≤ 6159 := (r.early (i := 14) (by omega) (by omega)).1
    have call := calls 14 (by omega) (.inl (by simp [crossingIndex,bad]))
    have : v 15 ≤ 6399 :=
      (stepAt code r len 14 (by decide) call).2.1 bad.2 (by omega)
    omega
  have call := calls 15 (by omega) (.inl (by simp [crossingIndex,bad]))
  have := stepAt code r len 15 (by decide) call
  have := (r.step 15 (by omega)).gain
  simp only [Nat.reduceAdd] at *
  omega

private theorem tailSpeed (code : MotionCode rom) (r : Recovery.Trace x b n v f) (len : 19 ≤ n)
    (calls : SelectedCalls rom x b v f air 19) (time : 16+i ≤ n) :
    v (16+i) ≤ tailLimit (decide (f 16 = 1)) i := by
  have gain (j : Nat) (hi : j < n) := (r.step j hi).gain
  have s16 := calls.sixteen code r len (by decide)
  by_cases right : f 16 = 1
  · have step (j : Nat) (lo : 16 ≤ j) (hi : j < 19) :=
      stepAt code r len j hi (calls j hi (.inr ⟨lo,right⟩))
    have s17 : v 17 ≤ 7083 ∧ (f 17 ≠ 1 → v 17 ≤ 6703) := by
      have := step 16 (by omega) (by omega)
      simp only [Nat.reduceAdd] at *
      omega
    have s18 : v 18 ≤ 7311 ∧ (f 18 ≠ 1 → v 18 ≤ 7159) := by
      have := step 17 (by omega) (by omega)
      have := gain 17 (by omega)
      simp only [Nat.reduceAdd] at *
      omega
    have s19 : v 19 ≤ 7615 := by
      have := step 18 (by omega) (by omega)
      have := gain 18 (by omega)
      simp only [Nat.reduceAdd] at *
      omega
    simp only [tailLimit,right,decide_true,↓reduceIte]
    split
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      all_goals simp only [Nat.reduceAdd] at *; omega
    rename_i late
    have start : 3 ≤ i := by omega
    clear late
    induction start with
    | refl => simpa using s19
    | @step j _ ih =>
      have := ih (by omega)
      have := gain (16+j) (by omega)
      rw [Nat.succ_eq_add_one,← Nat.add_assoc]
      omega
  simp only [tailLimit,decide_eq_true_eq,right,↓reduceIte]
  induction i with
  | zero => simpa using s16.2 right
  | succ i ih =>
    have := ih (by omega)
    have := gain (16+i) (by omega)
    rw [← Nat.add_assoc]
    omega

private theorem tailWindow (code : MotionCode rom) (r : Recovery.Trace x b n v f)
    (calls : SelectedCalls rom x b v f air 19) (len : 19 ≤ n) (hi : k ≤ 9) (endpt : 15+k ≤ n) :
    Window x (b+15) k (tailLimit (decide (f 16 = 1))) := by
  intro i time
  have := tailSpeed (i := i) code r len calls (by omega)
  have h := r.move (15+i) (by omega)
  rw [show 15+i+1 = 16+i by omega] at h
  rw [Nat.add_assoc b 15 i]
  have all : ∀ t : Bool, ∀ j : Fin 9, 0 ≤ tailLimit t j ∧ tailLimit t j < 10496 := by decide
  have bound : 0 ≤ tailLimit (decide (f 16 = 1)) i ∧
      tailLimit (decide (f 16 = 1)) i < 10496 := all _ ⟨i,by omega⟩
  omega

/-- Minimum loss after the lead check, allowing either facing. -/
def lateCost (k : Nat) : Int :=
  if k = 6 then 1056 else if k = 7 then 1136 else if k = 8 then 1184 else 1200

theorem SelectedCalls.price (code : MotionCode rom) (r : Recovery.Trace x b (15+k) v f)
    (calls : SelectedCalls rom x b v f air 19) (lo : 6 ≤ k) (hi : k ≤ 9) :
    lost x b + 6320 + lateCost k ≤ lost x (b+(15+k)) := by
  have loss := charge (tailWindow code r calls (by omega) hi (by omega))
  rw [Nat.add_assoc] at loss
  have all : ∀ side : Bool, ∀ i : Fin 10, 6 ≤ i.val →
      lateCost i.val ≤ deficit (tailLimit side) i.val := by decide
  have cost : lateCost k ≤ deficit (tailLimit (decide (f 16 = 1))) k :=
    all _ ⟨k,by omega⟩ lo
  have short : Recovery.Trace x b 21 v f :=
    ⟨r.start,fun i hi ↦ r.step i (by omega),fun i hi ↦ r.move i (by omega)⟩
  have gain := (pairedRecovery short).1
  unfold lost at loss ⊢
  omega

theorem tailPriceAt (code : MotionCode rom) (r : Recovery.Trace x b (15+k) v f)
    (calls : TailCalls rom x b v f air) (lo : 6 ≤ k) (hi : k ≤ 9) :
    lost x b + 6320 + lateCost k ≤ lost x (b+(15+k)) :=
  calls.selected.price code r lo hi

/-- The first six moves after the lead check cost the same minimum
for both facings. No movement hypothesis beyond move 21 is needed. -/
theorem tailPrice21 (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : TailCalls rom x b v f air) : lost x b + 7376 ≤ lost x (b+21) := by
  have := tailPriceAt (k := 6) code r calls (by decide) (by decide)
  simpa [lateCost,Int.add_assoc] using this

#print axioms tailPrice21

theorem tailLoss (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : TailCalls rom x b v f air) :
    lost x (b+15) + 1200 ≤ lost x (b+24) ∧
      (f 16 = 1 → lost x (b+15) + 1232 ≤ lost x (b+24)) := by
  have win := tailWindow code r calls.selected (by decide) (k := 9) (by decide) (by decide)
  have loss := charge win
  rw [show b+15+9 = b+24 by omega] at loss
  by_cases right : f 16 = 1
  · rw [decide_eq_true right,show deficit (tailLimit true) 9 = 1232 by decide] at loss
    omega
  rw [decide_eq_false right,show deficit (tailLimit false) 9 = 1200 by decide] at loss
  omega

theorem tailPrice (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : TailCalls rom x b v f air) :
    lost x b + 7520 ≤ lost x (b+24) ∧ (f 16 = 1 → lost x b + 7552 ≤ lost x (b+24)) := by
  have short : Recovery.Trace x b 21 v f :=
    ⟨r.start,fun i hi ↦ r.step i (by omega),fun i hi ↦ r.move i (by omega)⟩
  have lead := (pairedRecovery short).1
  have := tailLoss code r calls
  unfold lost at *
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.tailPrice
