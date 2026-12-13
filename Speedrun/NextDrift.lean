import Speedrun.TightBurst

namespace Speedrun.Warps.Skid
open BurstSteps

/-- With fewer than 528 subpixels of slack, at most two consecutive moves
can carry positive speed. This still rules out gains above a pixel. -/
theorem BurstSteps.looseMoves (steps : BurstSteps x v f l b) (slow : v l ≤ 255)
    (lo : l ≤ b) (short : b-l ≤ 15)
    (budget : 256*((b:Int)-l) - (x b-x l) < 528) :
    ∀ t, l ≤ t → t < b → x (t+1)-x t ≤ 256 ∧
      (256 ≤ v (t+1) → x (t+1)-x t ≤ 32 ∨
        (x (t+1)-x t ≤ 64 ∧ x t-x (t-1) ≤ 32)) := by
  have last (t : Nat) (start : l ≤ t) (finish : t < b)
      (paid : 256*((t:Int)+1-l) - (x (t+1)-x l) < 528) : x (t+1)-x t ≤ 256 ∧
      (256 ≤ v (t+1) → x (t+1)-x t ≤ 32 ∨
        (x (t+1)-x t ≤ 64 ∧ x t-x (t-1) ≤ 32)) := by
    obtain ⟨i,left,right,low,above⟩ := lastBelow (z := 256) (by omega : l ≤ t+1) (by omega : v l < 256)
    by_cases same : i = t+1
    · have stop := (steps.move (Nat.le_refl _) slow (by omega : l+(t-l) < b) (by omega)).1
      rw [show l+(t-l) = t by omega] at stop
      exact ⟨stop (by rw [← same]; omega),by rw [← same]; omega⟩
    have pre := steps.average slow (by omega : l+(i-l) ≤ b) (by omega)
    rw [show l+(i-l) = i by omega] at pre
    have post := steps.run left (by omega) (by omega : i+(t+1-i) ≤ b) (by omega)
      (fun j l h ↦ above j l (by omega))
    rw [show i+(t+1-i) = t+1 by omega] at post
    have length : t+1-i ≤ 2 := by
      have table : ∀ k : Fin 16, 3 ≤ k.val → distance k.val + 528 ≤ 256*(k.val:Int) := by decide
      apply Nat.le_of_not_gt
      intro long
      have := table ⟨t+1-i,by omega⟩ long
      simp only at this
      omega
    have bound (k : Nat) (h : i+k ≤ t) : x (i+k+1)-x (i+k) ≤ 16*(ceiling (k+1)/256) := by
      have move := (steps.move left (by omega) (by omega : i+k < b) (by omega)).2.1
        (above _ (by omega) (by omega))
      have speed := (steps.speed left (by omega) (by omega : i+(k+1) ≤ b) (by omega)).1
      rw [← Nat.add_assoc] at speed
      omega
    have first := bound 0 (by omega)
    simp only [Nat.add_zero] at first
    by_cases one : i = t
    · subst t
      rw [show ceiling (0+1) = 751 by decide] at first
      omega
    have second := bound 1 (by omega)
    rw [show ceiling (1+1) = 1167 by decide,show i+1 = t by omega] at second
    rw [show ceiling (0+1) = 751 by decide,show i+1 = t by omega,
      show i = t-1 by omega] at first
    omega
  have paid (k : Nat) (len : k ≤ b-l) :
      256*(((b-k:Nat):Int)-l) - (x (b-k)-x l) < 528 := by
    induction k with
    | zero => simpa using budget
    | succ k ih =>
      have := ih (by omega)
      have cap := last (b-(k+1)) (by omega) (by omega)
      rw [show b-(k+1)+1 = b-k by omega] at cap
      omega
  intro t start finish
  have := paid (b-(t+1)) (by omega)
  rw [show b-(b-(t+1)) = t+1 by omega] at this
  exact last t start finish (by omega)

theorem BurstSteps.looseCap (steps : BurstSteps x v f l b) (slow : v l ≤ 255)
    (lo : l ≤ b) (short : b-l ≤ 15)
    (budget : 256*((b:Int)-l) - (x b-x l) ≤ 463) :
    ∀ t, l ≤ t → t < b → x (t+1)-x t ≤ 256 :=
  fun t left right ↦ (steps.looseMoves slow lo short (by omega) t left right).1

/-- With two missed advances the rest have at most fifteen
subpixels of slack in total. -/
theorem twoMisses (cap : DriftCapAt x a b) (cost : slip x a b ≤ 463)
    (lo : a+1 ≤ i) (order : i < j) (hi : j < b)
    (one : x (i+1)-x i ≤ 32) (two : x (j+1)-x j ≤ 32) :
    17 ≤ x (i+1)-x i ∧ 17 ≤ x (j+1)-x j ∧
    ∀ t, a+1 ≤ t → t < b → t ≠ i → t ≠ j → 241 ≤ x (t+1)-x t := by
  have bound (p q : Nat) (left : a+1 ≤ p) (mid : p ≤ q) (right : q ≤ b) :
      x q - x p ≤ 256*((q:Int)-p) := by
    induction mid with
    | refl => omega
    | @step t l ih =>
      change p ≤ t at l
      have := ih (by omega)
      have := cap t (by omega) (by omega)
      rw [Nat.succ_eq_add_one]
      omega
  have := bound (a+1) i (by omega) lo (by omega)
  have := bound (i+1) j (by omega) order (by omega)
  have := bound (j+1) b (by omega) hi (by omega)
  unfold slip at cost
  refine ⟨by omega,by omega,?_⟩
  intro t l h ne ne'
  by_cases early : t < i
  · have := bound (a+1) t (by omega) l (by omega)
    have := bound (t+1) i (by omega) early (by omega)
    omega
  by_cases between : t < j
  · have := bound (i+1) t (by omega) (by omega) (by omega)
    have := bound (t+1) j (by omega) between (by omega)
    omega
  have := bound (j+1) t (by omega) (by omega) (by omega)
  have := bound (t+1) b (by omega) h (by omega)
  omega

def MissLimits (x : Nat → Int) (a b : Nat) :=
  DriftCapAt x a b ∧
  ∀ i j, a+1 ≤ i → i < j → j < b → x (i+1)-x i ≤ 32 → x (j+1)-x j ≤ 32 →
    17 ≤ x (i+1)-x i ∧ 17 ≤ x (j+1)-x j ∧
    ∀ t, a+1 ≤ t → t < b → t ≠ i → t ≠ j → 241 ≤ x (t+1)-x t

theorem missLimits (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (motion : FreezeSearch.MotionPrefix x a b) (cost : slip x a b ≤ 463) :
    MissLimits x a b := by
  have short := (shortlist candidate opening).1
  have time := candidate.1.2.2.1
  obtain ⟨v,f,slow,steps⟩ := motion
  rw [show min b (a+17) = b by omega] at steps
  have cap : DriftCapAt x a b :=
    steps.looseCap slow (by omega) (by omega) (by unfold slip at cost; omega)
  exact ⟨cap,fun _ _ ↦ twoMisses cap cost⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.looseCap
#print axioms Speedrun.Warps.Skid.twoMisses
#print axioms Speedrun.Warps.Skid.BurstSteps.looseMoves
