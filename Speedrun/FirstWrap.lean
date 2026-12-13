import Speedrun.ProbeHeight

namespace Speedrun.Warps.Skid.Heights

private theorem fromClamp (r s : Nat) (a : Rate r) (b : Rate s) :
    let v := clamp (1024 + r)
    let w := clamp (v + s)
    1024 ≤ v ∧ v ≤ 1136 ∧ 1024 ≤ w ∧ w ≤ 1280 := by
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;> decide

/-- A clamp can occur after a wrap where the height is too small
for the height mask. The three-move exclusion is row-independent. -/
private theorem afterClamp {y v : Nat → Int} {g : Nat → Nat}
    (inside : ∀ i ≤ 9, 1280 ≤ y i%4096)
    (moves : ∀ i, 1 ≤ i → i < 9 → Rate (g i) ∧ y (i+1) = y i + v i ∧
      (v (i+1)).toNat = clamp ((v i).toNat + g i))
    (lo : 1 ≤ k) (hi : k ≤ 6) (reset : v k = 1024) : False := by
  obtain ⟨r,p,h⟩ := moves k lo (by omega)
  obtain ⟨s,q,l⟩ := moves (k+1) (by omega) (by omega)
  have t := (moves (k+2) (by omega) (by omega)).2.1
  have caps := fromClamp _ _ r s
  rw [reset] at h
  change (v (k+1)).toNat = clamp (1024 + g k) at h
  simp only [Nat.add_assoc,Nat.reduceAdd,h] at l q t
  dsimp only at caps
  rw [← h] at caps
  rw [← h] at l
  rw [← l] at caps
  have := inside k (by omega)
  have := inside (k+1) (by omega)
  have := inside (k+2) (by omega)
  have := inside (k+3) (by omega)
  omega

/-- If the first step wraps from a legal height then its speed
exceeds 49 pixels. Either gravity clamps immediately or there
cannot be five more moves without a second wrap or a clamp. -/
theorem firstWrap {y v : Nat → Int} {g : Nat → Nat}
    (band : ∀ i ≤ 9, y i < 207*256 ∧ 1280 ≤ y i%4096) (positive : 0 ≤ y 1)
    (wrap : 65536 ≤ y 0 + v 0)
    (first : (v 1).toNat = clamp ((v 0).toNat + g 0))
    (moves : ∀ i, 1 ≤ i → i < 9 → Rate (g i) ∧ y (i+1) = y i + v i ∧
      (v (i+1)).toNat = clamp ((v i).toNat + g i)) : False := by
  have noReset (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 6) : v k ≠ 1024 :=
    fun h ↦ afterClamp (fun i e ↦ (band i e).2) moves lo hi h
  have bound (k : Nat) (h : k ≤ 5) :
      12544*(k : Int) ≤ y (k+1) ∧ 12544 ≤ v (k+1) := by
    induction k with
    | zero =>
      have := band 0 (by decide)
      have := band 1 (by decide)
      have := noReset 1 (by decide) (by decide)
      change 12544*(0 : Int) ≤ y 1 ∧ 12544 ≤ v 1
      unfold clamp at first
      split at first <;> omega
    | succ k ih =>
      have := ih (by omega)
      have := noReset (k+1+1) (by omega) (by omega)
      obtain ⟨_,add,change⟩ := moves (k+1) (by omega) (by omega)
      unfold clamp at change
      split at change <;> omega
  have last := bound 5 (by decide)
  simp only [Nat.reduceAdd] at last
  have := band 6 (by decide)
  omega

#print axioms firstWrap
end Speedrun.Warps.Skid.Heights
