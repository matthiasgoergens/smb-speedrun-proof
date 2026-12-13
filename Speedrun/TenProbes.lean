import Speedrun.FallingBand

namespace Speedrun.Warps.Skid

/-- A six- or seven-pixel step can skip all five landing offsets. If it
does, it must occur early, and the following speed clamp forces
a landing offset within three more steps. -/
theorem tenProbes {y v : Nat → Int}
    (inside : ∀ k ≤ 9, 1280 ≤ y k%4096)
    (moves : ∀ k < 9, 0 ≤ v k ∧ (v k ≤ 1407 ∨ 1536 ≤ v k ∧ v k ≤ 1551) ∧ y (k+1) = y k + v k ∧
      min 1024 (v k + 96) ≤ v (k+1) ∧ v (k+1) ≤ v k + 144 ∧
      (v (k+1) = 1024 ∨ v k + 96 ≤ v (k+1))) : False := by
  let edge := 4096*(y 0/4096+1)
  have first := inside 0 (by decide)
  have low (k : Nat) (h : k ≤ 9) : edge - 2816 ≤ y k := by
    induction k with
    | zero => unfold edge; omega
    | succ k ih =>
      have := ih (by omega)
      have := moves k (by omega)
      omega
  have below (k : Nat) (h : k ≤ 9) : y k < edge := by
    induction k with
    | zero => unfold edge; omega
    | succ k ih =>
      have prev := ih (by omega)
      obtain ⟨_,cap,step,_,_,clamp⟩ := moves k (by omega)
      apply Int.lt_of_not_ge
      intro crossed
      have band := inside (k+1) h
      have jump : 1280 < v k ∧ edge+1280 ≤ y (k+1) := by
        unfold edge at *
        omega
      by_cases early : k ≤ 5
      · have m1 := moves (k+1) (by omega)
        have m2 := moves (k+2) (by omega)
        have m3 := moves (k+3) (by omega)
        simp only [Nat.add_assoc,Nat.reduceAdd] at m1 m2 m3
        have total : 4096 ≤ v k + v (k+1) + v (k+2) + v (k+3) ∧
            v k + v (k+1) + v (k+2) + v (k+3) < 5376 := by
          rcases clamp with reset | next
          · omega
          rcases m1.2.2.2.2.2 with reset | next'
          · omega
          omega
        have := inside (k+4) (by omega)
        unfold edge at *
        omega
      obtain ⟨t,rfl⟩ : ∃ t, k = t+3 := ⟨k-3,by omega⟩
      have := low t (by omega)
      have := moves t (by omega)
      have s1 := moves (t+1) (by omega)
      have s2 := moves (t+2) (by omega)
      simp only [Nat.add_assoc,Nat.reduceAdd] at s1 s2
      omega
  have last := below 9 (by decide)
  have initial := (moves 0 (by decide)).1
  unfold edge at last
  have := bandSpan (y := y) (v := v) (g := 96) 0 9 (by decide) (by decide)
    initial (by omega) (fun k _ h ↦ by
      obtain ⟨_,_,step,fall,_⟩ := moves k h
      exact ⟨by simp [step],fall⟩)
  omega

#print axioms tenProbes
end Speedrun.Warps.Skid
