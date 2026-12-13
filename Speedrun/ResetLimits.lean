import Speedrun.DriftCount

namespace Speedrun.Warps.Skid

/-- A gain above 64 ending with a positive speed byte can use at most
three consecutive accelerations. The third reaches at most six
sixteenths of a pixel, even if the drift started much earlier. -/
theorem BurstSteps.resetLimits (steps : BurstSteps x v f l b) (start : v l ≤ 255)
    (time : b-l ≤ 15) (quiet : ¬ FastFour x v l b) (lo : l ≤ t) (hi : t < b) :
    x (t+1)-x t ≤ 256 ∧ (¬ LargeReset x v t → x (t+1)-x t ≤ 96) := by
  obtain ⟨reset,positive,_⟩ :=
    steps.move (Nat.le_refl l) start (by omega : l+(t-l) < b) (by omega)
  rw [show l+(t-l) = t by omega] at reset positive
  by_cases gain : x t+64 < x (t+1)
  · by_cases slow : v (t+1) ≤ 255
    · exact ⟨reset slow,fun absent ↦ (absent ⟨slow,gain⟩).elim⟩
    obtain ⟨i,left,right,low,above⟩ :=
      lastBelow (by omega : l ≤ t+1) (by omega : v l < 256)
    have short : t+1-i ≤ 3 := by
      apply Nat.le_of_not_gt
      intro long
      exact quiet ⟨t,by omega,hi,gain,fun j a b ↦ above j (by omega) b⟩
    have speed := (steps.speed left (by omega) (by omega : i+(t+1-i) ≤ b) (by omega)).1
    rw [show i+(t+1-i) = t+1 by omega] at speed
    unfold ceiling at speed
    have := positive (by omega)
    omega
  omega

/-- An arbitrary suffix may begin partway through an acceleration.
A gain above 64 with positive exit speed must be the third such
speed in a row. The preceding gain was at most 64. -/
theorem BurstSteps.suffixCount (steps : BurstSteps x v f l b) (start : v l ≤ 255)
    (time : b-l ≤ 15) (quiet : ¬ FastFour x v l b) (lo : l ≤ r) (hi : r+k ≤ b) :
    x (r+k)-x r ≤ 80*(k : Int) + 176*(resetCount x v r k : Int) + 16 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [resetCount]
    | succ k =>
      have prev := ih k (by omega) (by omega)
      have count := resetCount.mono x v r (by omega : k ≤ k+1)
      obtain ⟨cap,other⟩ := steps.resetLimits start time quiet (by omega : l ≤ r+k) (by omega)
      rw [Nat.add_succ,Nat.succ_eq_add_one]
      by_cases small : x (r+k+1)-x (r+k) ≤ 64
      · omega
      by_cases stop : v (r+k+1) ≤ 255
      · rw [resetCount,ite_eq_left (And.intro stop (by omega))]
        omega
      have gain := other (fun h ↦ stop h.1)
      obtain ⟨p,left,right,low,above⟩ :=
        lastBelow (by omega : l ≤ r+k+1) (by omega : v l < 256)
      have short : r+k+1-p ≤ 3 := by
        apply Nat.le_of_not_gt
        intro long
        exact quiet ⟨r+k,by omega,by omega,by omega,fun j a b ↦ above j (by omega) b⟩
      have speed (t : Nat) (lt : p < t) (le : t ≤ r+k+1) (early : t ≤ p+2) :
          x t - x (t-1) ≤ 64 := by
        have bound := (steps.speed left (by omega) (by omega : p+(t-p) ≤ b) (by omega)).1
        rw [show p+(t-p)=t by omega] at bound
        unfold ceiling at bound
        obtain ⟨_,_,_,move,_⟩ := steps (t-1) (by omega) (by omega)
        rw [show t-1+1=t by omega] at move
        have := move (above t lt le)
        omega
      have lt : p < r+k+1 := Nat.lt_of_le_of_ne right (fun e ↦ stop (by rw [← e]; omega))
      have third : p+3 = r+k+1 := by
        by_cases h : r+k+1 ≤ p+2
        · have := speed (r+k+1) (by omega) (by omega) h
          simp only [Nat.add_sub_cancel] at this
          omega
        omega
      cases k with
      | zero => simp only [Nat.add_zero] at *; omega
      | succ k =>
        have before := ih k (by omega) (by omega)
        have := resetCount.mono x v r (by omega : k ≤ k.succ+1)
        have early := speed (r+k.succ) (by omega) (by omega) (by omega)
        rw [show r+k.succ-1=r+k by omega] at early
        simp only [Nat.succ_eq_add_one] at *
        omega

/-- Keep the outer pair and also locate a reset from which at least
six more moves separate us from the last one. From this reset onwards
every exit is at or beyond 469, even if the drift had earlier reversals. -/
theorem BurstSteps.threeResets (steps : BurstSteps x v f l b) (start : v l ≤ 255)
    (time : b-l ≤ 15) (quiet : ¬ FastFour x v l b) (right : x l < 469*256)
    (clock : 200 ≤ l) (cost : 640*(b : Int) - x b ≤ 14480)
    (far : 477*256 ≤ x b) (many : 8 ≤ resetCount x v l (b-l)) :
    ∃ i m j, l ≤ i ∧ i ≤ m ∧ m+6 ≤ j ∧ j < b ∧
      i+resetCount x v l (b-l) ≤ j+1 ∧ LargeReset x v i ∧ LargeReset x v m ∧
      LargeReset x v j ∧ x (m+1) < 479*256 ∧ (∀ t, m < t → t ≤ b → 469*256 ≤ x t) := by
  have order : l ≤ b := by
    apply Nat.le_of_not_gt
    intro h
    rw [show b-l=0 by omega,resetCount] at many
    omega
  obtain ⟨p,q,lp,spread,finish,one,two⟩ := resetCount.span
    (by omega : 1 ≤ resetCount x v l (b-l))
  obtain ⟨r,lo,hi,below,after⟩ := lastBelow order right
  have reach (t : Nat) (a : r ≤ t) (z : t ≤ b) : x t ≤ x r + 256*((t : Int)-r) := by
    induction a with
    | refl => omega
    | @step t p ih =>
      change r ≤ t at p
      have := ih (by omega)
      have := (steps.resetLimits start time quiet (by omega : l ≤ t) z).1
      rw [Nat.succ_eq_add_one]
      omega
  by_cases eq : l = r
  · subst r
    have := reach (p+1) (by omega) (by omega)
    exact ⟨p,p,q,lp,by omega,by omega,by omega,spread,one,one,two,by omega,
      fun t h k ↦ after t (by omega) k⟩
  have seven : 7 ≤ resetCount x v r (b-r) := by
    have gain := steps.suffixCount start time quiet lo (by omega : r+(b-r) ≤ b)
    rw [show r+(b-r)=b by omega] at gain
    by_cases long : 13 ≤ b-r <;> omega
  obtain ⟨m,n,rm,space,last,three,four⟩ := resetCount.span (by omega :
    1 ≤ resetCount x v r (b-r))
  have := reach (m+1) (by omega) (by omega)
  refine ⟨min p m,m,max q n,by omega,by omega,by omega,by omega,by omega,
    ?_,three,?_,by omega,fun t h k ↦ after t (by omega) k⟩
  · rcases Nat.le_total p m with h | h
    · rwa [Nat.min_eq_left h]
    · rwa [Nat.min_eq_right h]
  · rcases Nat.le_total q n with h | h
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left h]

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.threeResets
#print axioms Speedrun.Warps.Skid.BurstSteps.suffixCount
