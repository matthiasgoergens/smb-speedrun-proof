import Speedrun.Offsets

namespace Speedrun.Warps.Offsets

/-- Facing away lowers the current speed bound by 40 units. Facing
right instead limits the next gain to 228. On moves six and fourteen
either choice loses at least one speed byte over the pair. -/
private theorem pair (r : Recovery.Trace x b n v f) (len : 15 ≤ n) (j : Nat) (slot : j = 6 ∨ j = 14) :
    x (b+j+1) - x (b+(j-1)) ≤ (if j = 6 then 352 else 768) := by
  have speed := r.early (i := j) (by omega) (by omega)
  have prev := r.move (j-1) (by omega)
  rw [Nat.add_assoc b (j-1) 1,show j-1+1 = j by omega] at prev
  have next := r.move j (by omega)
  have upper := r.speed (i := j) (by omega)
  have right := (r.step j (by omega)).right
  unfold Recovery.limit at upper
  split <;> omega

/-- Four pixels through any of the first eight moves. Pairing
moves six and seven removes the last sixteen excess subpixels. -/
theorem firstEight (r : Recovery.Trace x b 21 v f) (time : j ≤ 8) :
    x (b+j) - x b ≤ 1024 := by
  by_cases early : j ≤ 7
  · have h := charge (recovery_window r (k := j) (by omega) (by omega))
    have all : ∀ q : Fin 8, 640*(q.val : Int) - deficit Recovery.limit q.val ≤ 816 :=
      by decide
    have bound : 640*(j : Int) - deficit Recovery.limit j ≤ 816 := all ⟨j,by omega⟩
    unfold lost at h
    omega
  rw [show j = 8 by omega]
  have a := charge (recovery_window r (k := 5) (by decide) (by decide))
  rw [show deficit Recovery.limit 5 = 2752 by decide] at a
  have middle : x (b+7) - x (b+5) ≤ 352 := pair r (by decide) 6 (.inl rfl)
  have last : x (b+8) - x (b+7) ≤ max 0 (16*(v 8/256)) := r.move 7 (by decide)
  have speed : v 8 ≤ 3663 := r.speed (i := 7) (by decide)
  unfold lost at a
  omega

/-- Pairing moves six and seven already helps at the camera check
when the recovery clock starts two moves late. -/
theorem pairedPrefix (r : Recovery.Trace x b n v f) (len : 15 ≤ n) :
    x (b+13) - x b ≤ 2512 ∧ x (b+15) - x b ≤ 3280 := by
  have a := charge (recovery_window r (k := 5) (by omega) (by decide))
  have mid : Window x (b+7) 6 (fun i ↦ Recovery.limit (7+i)) := by
    intro i hi
    rw [Nat.add_assoc b 7 i]
    exact recovery_window r (k := 13) (by omega) (by decide) (7+i) (by omega)
  have c := charge mid
  have first : x (b+7) - x (b+5) ≤ 352 := pair r len 6 (.inl rfl)
  have last : x (b+15) - x (b+13) ≤ 768 := pair r len 14 (.inr rfl)
  rw [show deficit Recovery.limit 5 = 2752 by decide] at a
  rw [show deficit (fun i ↦ Recovery.limit (7+i)) 6 = 2128 by decide, show b+7+6 = b+13 by omega] at c
  unfold lost at a c
  omega

theorem pairedNineteen (r : Recovery.Trace x b 19 v f) :
    x (b+13) - x b ≤ 2512 ∧ lost x b + 6976 ≤ lost x (b+19) := by
  have tail : Window x (b+15) 4 (fun i ↦ Recovery.limit (15+i)) := by
    intro i hi
    rw [Nat.add_assoc b 15 i]
    exact recovery_window r (k := 19) (by decide) (by decide) (15+i) (by omega)
  have e := charge tail
  rw [show deficit (fun i ↦ Recovery.limit (15+i)) 4 = 656 by decide,
      show b+15+4 = b+19 by omega] at e
  have := pairedPrefix r (by decide)
  unfold lost at e ⊢
  omega

/-- Two disjoint pairs save 32 subpixels over the sum of the
individual movement bounds. Both pairs finish by move fifteen. -/
theorem pairedRecovery (r : Recovery.Trace x b 21 v f) :
    x (b+15) - x b ≤ 3280 ∧ lost x b + 7136 ≤ lost x (b+21) := by
  have tail : Window x (b+15) 6 (fun i ↦ Recovery.limit (15+i)) := by
    intro i hi
    rw [Nat.add_assoc b 15 i]
    exact recovery_window r (k := 21) (by decide) (by decide) (15+i) (by omega)
  have e := charge tail
  rw [show deficit (fun i ↦ Recovery.limit (15+i)) 6 = 816 by decide,
      show b+15+6 = b+21 by omega] at e
  have := pairedPrefix r (by decide)
  unfold lost at e ⊢
  omega

private def speedAt (i : Nat) : Int :=
  if i = 0 then 255 else if i < 15 then 295+416*(i : Int) else 6575+456*((i : Int)-15)

private def position : Nat → Int
  | 0 => 0
  | i+1 => position i + 16*(speedAt (i+1)/256)

/-- Both extrema are attained together in the relaxed trace model.
This does not assert that a controller sequence realises the trace. -/
theorem pairedRecovery_tight :
    ∃ x v f, Recovery.Trace x 0 21 v f ∧
      x 15 - x 0 = 3280 ∧ lost x 0 + 7136 = lost x 21 := by
  refine ⟨position, speedAt, fun i => if i < 15 then 2 else 1, ?_, by decide, by decide⟩
  refine ⟨by decide, ?_, ?_⟩
  · intro i _
    constructor <;> unfold speedAt <;> repeat' split
    all_goals omega
  · intro i _
    rw [Nat.zero_add, position]
    omega

end Speedrun.Warps.Offsets
#print axioms Speedrun.Warps.Offsets.pairedRecovery
#print axioms Speedrun.Warps.Offsets.pairedRecovery_tight
