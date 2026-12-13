import Speedrun.DriftLanding

namespace Speedrun.Warps.Skid

/-- Pre-collision speed w, with z the speed carried to the next call.
At a fast reset the move pays for the backwards wall correction. -/
def BurstStep (x y v z : Int) (face next : Nat) :=
  ∃ w : Int, Recovery.Step v w face next ∧ z ≤ max w 255 ∧
    (256 ≤ z → y-x ≤ 16*(z/256)) ∧
    (z ≤ 255 → w ≤ 6575 → y-x ≤ 256) ∧
    (z ≤ 255 → 2816 ≤ v → y-x ≤ max 0 (16*(w/256)-256))

def BurstSteps (x v : Nat → Int) (f : Nat → Nat) (l b : Nat) :=
  ∀ t, l ≤ t → t < b → BurstStep (x t) (x (t+1)) (v t) (v (t+1)) (f t) (f (t+1))

namespace BurstSteps

def ceiling (n : Nat) : Int := 335 + 416*(n : Int)

def distance : Nat → Int
  | 0 => 0
  | k+1 => distance k + 16*(ceiling (k+1)/256)

variable {x v : Nat → Int} {f : Nat → Nat} {l b i : Nat}

theorem speed (steps : BurstSteps x v f l b) (start : l ≤ i) (slow : v i ≤ 255)
    (time : i+k ≤ b) (short : k ≤ 15) :
    v (i+k) ≤ ceiling k ∧ (f (i+k) ≠ 1 → v (i+k) ≤ ceiling k - 40) := by
  unfold ceiling
  induction k with
  | zero => simp only [Nat.add_zero]; omega
  | succ k ih =>
    obtain ⟨upper,away⟩ := ih (by omega) (by omega)
    obtain ⟨_,step,out,_⟩ := steps (i+k) (by omega) (by omega)
    have := step.gain
    have := step.right
    have := step.turn
    rw [Nat.add_succ,Nat.succ_eq_add_one]
    omega

theorem move (steps : BurstSteps x v f l b) (start : l ≤ i) (slow : v i ≤ 255)
    (time : i+k < b) (short : k < 15) :
    (v (i+k+1) ≤ 255 → x (i+k+1)-x (i+k) ≤ 256) ∧
    (256 ≤ v (i+k+1) → x (i+k+1)-x (i+k) ≤ 16*(v (i+k+1)/256)) ∧
    (v (i+k+1) ≤ 255 → 2816 ≤ v (i+k) →
      x (i+k+1)-x (i+k) ≤ max 0 (16*(ceiling (k+1)/256)-256)) := by
  obtain ⟨upper,away⟩ := steps.speed start slow (by omega : i+k ≤ b) (by omega)
  obtain ⟨w,step,_,air,stop,wall⟩ := steps (i+k) (by omega) time
  have low := step.gain
  have right := step.right
  have bound : w ≤ ceiling (k+1) := by unfold ceiling at *; omega
  exact ⟨fun h ↦ stop h (by unfold ceiling at bound; omega),air,
    fun h fast ↦ Int.le_trans (wall h fast) (by omega)⟩

theorem early (steps : BurstSteps x v f l b) (start : l ≤ i) (slow : v i ≤ 255)
    (time : i+k < b) (short : k < 9) :
    x (i+k+1)-x (i+k) ≤ 256 := by
  obtain ⟨stop,air,_⟩ := steps.move start slow time (by omega)
  have := (steps.speed start slow (show i+(k+1) ≤ b by omega) (by omega)).1
  rw [← Nat.add_assoc] at this
  unfold ceiling at this
  by_cases h : v (i+k+1) ≤ 255
  · exact stop h
  have := air (by omega)
  omega

theorem shortTravel (steps : BurstSteps x v f l b) (start : l ≤ i) (slow : v i ≤ 255)
    (time : i+k ≤ b) (short : k ≤ 9) :
    x (i+k)-x i ≤ 256*(k : Int) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih (by omega) (by omega)
    have := steps.early start slow (by omega : i+k < b) short
    rw [Nat.add_succ,Nat.succ_eq_add_one]
    omega

theorem run (steps : BurstSteps x v f l b) (start : l ≤ i) (slow : v i ≤ 255)
    (time : i+k ≤ b) (short : k ≤ 15)
    (fast : ∀ j, i < j → j ≤ i+k → 256 ≤ v j) :
    x (i+k)-x i ≤ distance k := by
  induction k with
  | zero => simp [distance]
  | succ k ih =>
    have := ih (by omega) (by omega) (fun j a c ↦ fast j a (by omega))
    have := (steps.move start slow (by omega : i+k < b) short).2.1
      (fast _ (by omega) (by omega))
    have upper := (steps.speed start slow time short).1
    rw [Nat.add_succ,Nat.succ_eq_add_one] at upper ⊢
    rw [distance]
    omega

/-- Reaching speed byte eleven on move six requires facing Right.
Then move seven cannot reach byte twelve. -/
theorem seven (steps : BurstSteps x v f l b) (start : l ≤ i) (slow : v i ≤ 255)
    (time : i+7 ≤ b) (fast : ∀ j, i < j → j ≤ i+7 → 256 ≤ v j) :
    x (i+7)-x i ≤ distance 7 - 16 := by
  have first := steps.run start slow (by omega : i+5 ≤ b) (by decide)
    (fun j a c ↦ fast j a (by omega))
  have six := (steps.move start slow (by omega : i+5 < b) (by decide)).2.1
    (fast _ (by omega) (by omega))
  have last := (steps.move start slow (by omega : i+6 < b) (by decide)).2.1
    (fast _ (by omega) (by omega))
  obtain ⟨cap,away⟩ := steps.speed start slow (by omega : i+6 ≤ b) (by decide)
  have finish := (steps.speed start slow time (by decide)).1
  obtain ⟨w,step,out,_⟩ := steps (i+6) (by omega) (by omega)
  have := step.right
  have := fast (i+6) (by omega) (by omega)
  have : distance 7 = distance 5 + 368 := by decide
  simp only [Nat.reduceAdd,Nat.add_assoc,ceiling] at *
  omega

theorem sustained (steps : BurstSteps x v f l b) (start : l ≤ i) (slow : v i ≤ 255)
    (time : i+k ≤ b) (long : 7 ≤ k) (short : k ≤ 15)
    (fast : ∀ j, i < j → j ≤ i+k → 256 ≤ v j) :
    x (i+k)-x i ≤ distance k - 16 := by
  induction long with
  | refl => exact steps.seven start slow time fast
  | @step k long ih =>
    have := ih (by omega) (by omega) (fun j a c ↦ fast j a (by omega))
    have := (steps.move start slow (by omega : i+k < b) short).2.1
      (fast _ (by omega) (by omega))
    have upper := (steps.speed start slow time short).1
    rw [Nat.add_succ,Nat.succ_eq_add_one] at upper ⊢
    rw [distance]
    simp only [Nat.succ_eq_add_one] at upper
    omega

/-- The final move either resets high speed against the wall or
starts below byte eleven, restricting progress one move earlier. -/
def ending (k : Nat) : Int :=
  max (distance k - 16 + max 0 (16*(ceiling (k+1)/256)-256))
      (distance (k-1) - 16 + 160 + 256)

theorem segment (steps : BurstSteps x v f l b) (start : l ≤ i) (slow : v i ≤ 255)
    (time : i+k < b) (long : 10 ≤ k) (short : k < 15)
    (fast : ∀ j, i < j → j ≤ i+k → 256 ≤ v j) (stop : v (i+k+1) ≤ 255) :
    x (i+k+1)-x i ≤ ending k := by
  obtain ⟨bound,_,hit⟩ := steps.move start slow time short
  unfold ending
  by_cases high : 2816 ≤ v (i+k)
  · have := hit stop high
    have := steps.sustained start slow (by omega : i+k ≤ b) (by omega) (by omega) fast
    omega
  have := bound stop
  have sub := steps.sustained start slow (by omega : i+(k-1) ≤ b) (by omega) (by omega)
    (fun j a c ↦ fast j a (by omega))
  have prev := (steps.move start slow (by omega : i+(k-1) < b) (by omega)).2.1
    (fast _ (by omega) (by omega))
  rw [show i+(k-1)+1 = i+k by omega] at prev
  omega

private theorem price {k : Nat} (long : 10 ≤ k) (short : k < 15) :
    1120 ≤ 256*((k : Int)+1) - ending k ∨
    6048 - 384*((k : Int)+1) < 256*((k : Int)+1) - ending k := by
  have table : ∀ j : Fin 15, 10 ≤ j.val →
      1120 ≤ 256*((j.val : Int)+1) - ending j.val ∨
      6048 - 384*((j.val : Int)+1) < 256*((j.val : Int)+1) - ending j.val := by decide
  exact table ⟨k,short⟩ long

private theorem firstSlow (time : m ≤ b) (stop : v b ≤ 255) :
    ∃ t, m ≤ t ∧ t ≤ b ∧ v t ≤ 255 ∧ ∀ j, m ≤ j → j < t → 256 ≤ v j := by
  suffices ∀ n j, b-j ≤ n → j ≤ b →
      ∃ t, j ≤ t ∧ t ≤ b ∧ v t ≤ 255 ∧ ∀ q, j ≤ q → q < t → 256 ≤ v q from
    this b m (by omega) time
  intro n
  induction n with
  | zero =>
    intro j len last
    exact ⟨b,last,by omega,stop,by intros; omega⟩
  | succ n ih =>
    intro j len last
    by_cases slow : v j ≤ 255
    · exact ⟨j,by omega,last,slow,by intros; omega⟩
    have more : j < b := by
      by_cases eq : j = b
      · rw [eq] at slow; contradiction
      omega
    obtain ⟨t,start,finish,low,above⟩ := ih (j+1) (by omega) more
    refine ⟨t,by omega,finish,low,?_⟩
    intro q lo hi
    by_cases eq : q = j
    · subst q; omega
    exact above q (by omega) hi

/-- Any move gaining more than one pixel lies in a long run of
positive speed. Charge that run including its terminating reset. -/
theorem burst (steps : BurstSteps x v f l b) (start : v l ≤ 255) (stop : v b ≤ 255)
    (duration : b-l ≤ 15) (lo : l ≤ m) (hi : m < b) (gain : x m+256 < x (m+1)) :
    1120 ≤ 256*((b : Int)-l)-(x b-x l) ∨
    6048 - 384*((b : Int)-l) < 256*((b : Int)-l)-(x b-x l) := by
  obtain ⟨i,first,before,slow,above⟩ := lastBelow (z := 256) lo (by omega : v l < 256)
  have clear : v i ≤ 255 := by omega
  have exactTime : i+(m-i) = m := by omega
  have long : 9 ≤ m-i := by
    apply Nat.le_of_not_gt
    intro short
    have := steps.early first clear (by omega : i+(m-i) < b) short
    rw [exactTime] at this
    omega
  have fast : 256 ≤ v (m+1) := by
    have bound := (steps.move first clear (by omega : i+(m-i) < b) (by omega)).1
    rw [exactTime] at bound
    omega
  obtain ⟨t,after,finish,reset,positive⟩ := firstSlow (show m+1 ≤ b from hi) stop
  have late : m+1 < t := by
    by_cases eq : m+1 = t
    · rw [eq] at fast; omega
    omega
  let k := t-i-1
  have size : 10 ≤ k ∧ k < 15 := by unfold k; omega
  have eq : i+k+1 = t := by unfold k; omega
  have block := steps.segment first clear (by omega : i+k < b) size.1 size.2
    (fun j a c ↦ by
      by_cases early : j ≤ m
      · exact above j a early
      exact positive j (by omega) (by omega)) (by rw [eq]; exact reset)
  rw [eq] at block
  have earlier := steps.shortTravel (Nat.le_refl _) start (by omega : l+(i-l) ≤ b) (by omega)
  have suffix := steps.shortTravel (by omega : l ≤ t) reset (by omega : t+(b-t) ≤ b) (by omega)
  rw [show l+(i-l) = i by omega] at earlier
  rw [show t+(b-t) = b by omega] at suffix
  have := price size.1 size.2
  omega

end BurstSteps
end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.burst
