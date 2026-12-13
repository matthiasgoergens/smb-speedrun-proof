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

theorem TailCalls.step (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : TailCalls rom x b v f air) (j : Nat) (lo : 14 ≤ j) (hi : j < 19) :
      (f j = 1 → v (j+1) ≤ max 711 (v j + 228)) ∧
      (f (j+1) ≠ 1 → v j < 6400 → v (j+1) ≤ 6399) ∧
      (f j = 1 → f (j+1) ≠ 1 → v (j+1) ≤ max 6399 (v j - 152)) := by
  by_cases pos : 256 ≤ v j
  · obtain ⟨right,cap,turn⟩ := (calls j lo hi).walkTurn code pos
    exact ⟨fun face ↦ by have := right face; omega,
        fun away low ↦ cap low (.inl away),
        fun face away ↦ by have := turn face away; omega⟩
  have := (r.step j (by omega)).gain
  omega

private theorem tailSpeed (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : TailCalls rom x b v f air) (time : i < 9) :
    v (16+i) ≤ tailLimit (decide (f 16 = 1)) i := by
  have step := calls.step code r
  have gain (j : Nat) (hi : j < 24) := (r.step j hi).gain
  have s15 : v 15 ≤ 6575 ∧ (f 15 ≠ 1 → v 15 ≤ 6399) := by
    have upper : v 14 ≤ 6159 := (r.early (i := 14) (by decide) (by decide)).1
    exact ⟨(r.early (i := 15) (by decide) (by decide)).1,
      fun h ↦ (step 14 (by decide) (by decide)).2.1 h (by omega)⟩
  have s16 : v 16 ≤ 6855 ∧ (f 16 ≠ 1 → v 16 ≤ 6423) := by
    have := step 15 (by decide) (by decide)
    have := gain 15 (by decide)
    simp only [Nat.reduceAdd] at *
    omega
  by_cases right : f 16 = 1
  · have s17 : v 17 ≤ 7083 ∧ (f 17 ≠ 1 → v 17 ≤ 6703) := by
      have := step 16 (by decide) (by decide)
      simp only [Nat.reduceAdd] at *
      omega
    have s18 : v 18 ≤ 7311 ∧ (f 18 ≠ 1 → v 18 ≤ 7159) := by
      have := step 17 (by decide) (by decide)
      have := gain 17 (by decide)
      simp only [Nat.reduceAdd] at *
      omega
    have s19 : v 19 ≤ 7615 := by
      have := step 18 (by decide) (by decide)
      have := gain 18 (by decide)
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

theorem tailLoss (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : TailCalls rom x b v f air) :
    lost x (b+15) + 1200 ≤ lost x (b+24) ∧
      (f 16 = 1 → lost x (b+15) + 1232 ≤ lost x (b+24)) := by
  have win : Window x (b+15) 9 (tailLimit (decide (f 16 = 1))) := by
    intro i time
    have := tailSpeed code r calls time
    have h := r.move (15+i) (by omega)
    rw [show 15+i+1 = 16+i by omega] at h
    rw [Nat.add_assoc b 15 i]
    have all : ∀ t : Bool, ∀ j : Fin 9, 0 ≤ tailLimit t j ∧ tailLimit t j < 10496 := by decide
    have bound : 0 ≤ tailLimit (decide (f 16 = 1)) i ∧
        tailLimit (decide (f 16 = 1)) i < 10496 := all _ ⟨i,time⟩
    omega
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
