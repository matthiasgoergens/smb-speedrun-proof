import Speedrun.TenProbes
namespace Speedrun.Warps.Skid

def FallUpdate (v w : Int) :=
  (w = 1024 ∧ 1024 ≤ v + 144) ∨
  (v + 96 ≤ w ∧ w ≤ v + 144 ∧ (w < 1024 ∨ w%256 < 128))

theorem FallUpdate.cap (step : FallUpdate v w) (bound : v ≤ 1551) :
    w ≤ 1663 := by unfold FallUpdate at step; omega

theorem skipBlocked {b p v q u r w s : Int}
    (before : -271 ≤ p ∧ p < 0) (cross : 1280 ≤ p + v) (cap : v ≤ 1551)
    (one : FallUpdate v u) (two : FallUpdate u w)
    (next : q = p + v + u) (third : r = q + w)
    (band : 1280 ≤ (r+4096*b)%4096)
    (last : w ≤ 1407 → ∃ t, FallUpdate w t ∧ s = r + t ∧ 1280 ≤ (s+4096*b)%4096) :
    False := by
  have bound := one.cap cap
  have cut : r < 4096 := by
    unfold FallUpdate at two
    omega
  have small : w ≤ 1407 := by
    unfold FallUpdate at one two
    omega
  specialize last small
  rcases last with ⟨t,step,eq,inside⟩
  unfold FallUpdate at one two step
  omega

/-- The fall rate may change after every update. Only the very
first high-speed overshoot must be followed by a clamp. -/
theorem probeRow {n : Nat} (length : 6 ≤ n) {y v : Nat → Int}
    (inside : ∀ k ≤ n, 1280 ≤ y k%4096)
    (down : ∀ k ≤ n, 0 ≤ v k)
    (initial : v 0 ≤ 1551) (reset : 1407 < v 0 → v 1 = 1024)
    (moves : ∀ k < n, v k ≤ 1807 →
      y (k+1) = y k + v k ∧ FallUpdate (v k) (v (k+1))) :
    ∀ j ≤ n, 4096*(y 0/4096)+1280 ≤ y j ∧ y j < 4096*(y 0/4096+1) ∧ v j ≤ 1551 := by
  let row := y 0/4096+1
  let edge := 4096*row
  have stay (j : Nat) (h : j ≤ n) :
      edge - 2816 ≤ y j ∧ y j < edge ∧ v j ≤ 1551 ∧
      (1407 < v j → j = 0 ∨ (1536 ≤ v j ∧ edge - 1424 ≤ y j)) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases j with
      | zero =>
        have := inside 0 (by omega)
        unfold edge row
        omega
      | succ k =>
        obtain ⟨lo,hi,cap,fast⟩ := ih k (by omega) (by omega)
        obtain ⟨pos,step⟩ := moves k (by omega) (by omega)
        have nonneg := down k (by omega)
        have below : y (k+1) < edge := by
          apply Int.lt_of_not_ge
          intro crossed
          have band := inside (k+1) h
          have jump : edge+1280 ≤ y (k+1) := by unfold edge at *; omega
          by_cases early : k+4 ≤ n
          · have m1 := moves (k+1) (by omega) (by have := step.cap cap; omega)
            simp only [Nat.add_assoc,Nat.reduceAdd] at m1
            have m2 := moves (k+2) (by omega) (by
              have := step.cap cap
              have next := m1.2
              unfold FallUpdate at next
              omega)
            simp only [Nat.add_assoc,Nat.reduceAdd] at m2
            apply skipBlocked (b := row) (p := y k-edge) (v := v k)
              (q := y (k+2)-edge) (r := y (k+3)-edge) (s := y (k+4)-edge)
              (by omega) (by omega) cap step m1.2 (by omega) (by omega)
            · simpa [edge] using inside (k+3) (by omega)
            intro bound
            obtain ⟨add,_⟩ := moves (k+3) (by omega) (by have := m2.2.cap (by omega); omega)
            simp only [Nat.add_assoc,Nat.reduceAdd] at add
            exact ⟨_,m2.2,by omega,by simpa [edge] using inside (k+4) (by omega)⟩
          obtain ⟨t,rfl⟩ : ∃ t, k = t+3 := ⟨k-3,by omega⟩
          have first := ih t (by omega) (by omega)
          have prev (i : Nat) (l : i ≤ t+2) :
              y (i+1) = y i + v i ∧ v (i+1) ≤ v i + 144 := by
            obtain ⟨add,change⟩ := moves i (by omega) (by have := ih i (by omega) (by omega); omega)
            unfold FallUpdate at change
            exact ⟨add,by omega⟩
          have := prev t (by omega)
          have p1 := prev (t+1) (by omega)
          have p2 := prev (t+2) (by omega)
          simp only [Nat.add_assoc,Nat.reduceAdd] at p1 p2
          omega
        unfold FallUpdate at step
        have bound : v k ≤ 1407 ∨ v (k+1) = 1024 := by
          by_cases high : 1407 < v k
          · rcases fast high with rfl | near
            · exact .inr (reset high)
            omega
          omega
        omega
  intro j h
  have := stay j h
  unfold edge row at this
  omega

theorem varyingProbes {y v : Nat → Int}
    (inside : ∀ k ≤ 9, 1280 ≤ y k%4096)
    (down : ∀ k ≤ 9, 0 ≤ v k)
    (initial : v 0 ≤ 1551) (reset : 1407 < v 0 → v 1 = 1024)
    (moves : ∀ k < 9, v k ≤ 1807 →
      y (k+1) = y k + v k ∧ FallUpdate (v k) (v (k+1))) : False := by
  have stay := probeRow (by decide : 6 ≤ 9) inside down initial reset moves
  have := stay 9 (by decide)
  have := stay 0 (by decide)
  have := bandSpan (y := y) (v := v) (g := 96) 0 9 (by decide) (by decide)
    (down 0 (by decide)) (by omega) (fun k _ h ↦ by
      obtain ⟨pos,step⟩ := moves k h (by have := stay k (by omega); omega)
      unfold FallUpdate at step
      exact ⟨by omega,by omega⟩)
  omega

#print axioms varyingProbes
end Speedrun.Warps.Skid
