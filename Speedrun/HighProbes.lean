import Speedrun.ProbeHeight

namespace Speedrun.Warps.Skid.Heights

/-- After clamping to four pixels per update the next two speeds
are at most 1136 and 1280. Three moves must leave the current band
and none can skip the five forbidden offsets of the following row.
Check all remaining suffix lengths for a clamp by the fifth probe. -/
private theorem clamped : ∀ i : Fin 5, bits (9-i.val) 1024 = 0 := by
  decide +kernel

/-- With no height wrap, five moves of at least sixteen pixels
would exceed the last legal height. A clamp before that point
would prevent the remaining probes from staying in the band. -/
theorem highBlocked {y v : Nat → Int} {g : Nat → Nat}
    (band : ∀ i ≤ 9, y i < 207*256 ∧ 1280 ≤ y i%4096)
    (down : ∀ i ≤ 9, 0 ≤ v i)
    (start : 35348 < y 0) (fast : 4096 ≤ v 0)
    (moves : ∀ i < 9, Rate (g i) ∧ y (i+1) = y i + v i ∧
      (v (i+1)).toNat = clamp ((v i).toNat + g i)) : False := by
  have bound (i : Nat) (h : i ≤ 4) : 35348 + 4096*(i : Int) < y i ∧ 4096 ≤ v i := by
    induction i with
    | zero => simpa using And.intro start fast
    | succ i ih =>
      obtain ⟨height,speed⟩ := ih (by omega)
      obtain ⟨_,add,update⟩ := moves i (by omega)
      have next : 35348 + 4096*((i+1 : Nat) : Int) < y (i+1) := by omega
      refine ⟨next,?_⟩
      unfold clamp at update
      split at update
      · have hit := suffix band down moves (9-(i+1)) (i+1) (by omega) (by omega)
        have empty : bits (9-(i+1)) 1024 = 0 := clamped ⟨i+1,by omega⟩
        rw [update,empty] at hit
        simp at hit
      omega
  have := bound 4 (by decide)
  have : y 5 = y 4 + v 4 := (moves 4 (by decide)).2.1
  have := (band 5 (by decide)).1
  omega

#print axioms highBlocked
end Speedrun.Warps.Skid.Heights
