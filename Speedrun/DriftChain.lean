import Speedrun.BurstBudget
import Speedrun.BurstCall
import Speedrun.SkidDrift

namespace Speedrun.Warps.Skid
open Selector

/-- The impact and release leave no positive speed byte. Between
them link positions, packed velocities and facing, allowing a
different input and wall correction on every update. -/
def DriftChain (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ (v : Nat → Int) (f : Nat → Nat), v (a+1) ≤ (255 : Int) ∧ v b ≤ 255 ∧
    ∀ t, a+1 ≤ t → t < b →
      BurstCall rom (x t) (x (t+1)) (v t) (v (t+1)) (f t) (f (t+1))

theorem BurstSteps.onlyTwelve (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255) (stop : v b ≤ 255)
    (lo : a+1 ≤ m) (hi : m < b) (gain : x m+256 < x (m+1)) :
    b = a+13 ∧ x b < 477*256 ∧ 1120 ≤ slip x a b := by
  have time := (shortlist candidate opening).1
  obtain ⟨_,limit,sched⟩ := schedule candidate opening
  obtain ⟨_,_,_,_,_,_,cases⟩ := sched left right
  have cost := steps.burst start stop (by omega) lo hi gain
  unfold slip at *
  have := cases (by omega)
  omega

theorem DriftChain.cap (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (path : DriftChain rom x a b) :
    ∀ t, a+1 ≤ t → t < b → x (t+1)-x t ≤ 256 := by
  obtain ⟨v,f,start,stop,moves⟩ := path
  have steps : BurstSteps x v f (a+1) b :=
    fun t lo hi ↦ (moves t lo hi).bound movement wall
  intro t lo hi
  apply Int.le_of_not_gt
  intro fast
  have := steps.onlyTwelve candidate opening left right start stop lo hi (by omega)
  omega

/-- At twelve moves the only possible burst before a forward
release would be move ten. It must hit the wall on move eleven,
losing at least 1232 units across the drift. -/
theorem BurstSteps.twelve {v x : Nat → Int} {f : Nat → Nat} {l m b : Nat}
    (steps : BurstSteps x v f l b) (start : v l ≤ 255) (stop : v b ≤ 255)
    (len : b = l+12) (lo : l ≤ m) (hi : m < b) (gain : x m+256 < x (m+1))
    (release : v (l+11) < 2816)
    (brake : 4352 ≤ v (l+10) → v (l+11) < 2816 → v (l+11) ≤ 255) :
    x b-x l ≤ 1840 := by
  have big : 4352 ≤ v (m+1) := by
    obtain ⟨reset,retained,_⟩ := steps.move (Nat.le_refl l) start
      (by omega : l+(m-l) < b) (by omega)
    rw [show l+(m-l) = m by omega] at reset retained
    omega
  have long : l+9 ≤ m := by
    apply Nat.le_of_not_gt
    intro early
    have := steps.early (Nat.le_refl l) start (by omega : l+(m-l) < b) (by omega)
    rw [show l+(m-l) = m by omega] at this
    omega
  have hit : m+1 = l+10 := by
    by_cases last : m+1 = b
    · rw [last] at big; omega
    by_cases prior : m+1 = l+11
    · rw [prior] at big; omega
    omega
  rw [hit] at big
  have fast (j : Nat) (first : l < j) (endTime : j ≤ l+10) : 256 ≤ v j := by
    by_cases final : j = l+10
    · exact final.symm ▸ (by omega : 256 ≤ v (l+10))
    apply Int.le_of_not_gt
    intro slow
    have := steps.early (by omega : l ≤ j) (by omega) (by omega : j+(m-j) < b) (by omega)
    rw [show j+(m-j) = m by omega] at this
    omega
  have span := steps.sustained (Nat.le_refl l) start (by omega : l+10 ≤ b)
    (by decide) (by decide) fast
  have reset := brake big release
  have back := (steps.move (Nat.le_refl l) start (by omega : l+10 < b) (by decide)).2.2
    reset (by omega)
  have last := steps.early (by omega : l ≤ l+11) reset (by omega : l+11+0 < b) (by decide)
  rw [show distance 10 = 1552 by decide] at span
  rw [show ceiling (10+1) = 4911 by decide] at back
  subst b
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

/-- Require the final background call to move Mario strictly
forward from the raw horizontal position. -/
def PushChain (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ (v : Nat → Int) (f : Nat → Nat), v (a+1) ≤ 255 ∧
    ∀ t, a+1 ≤ t → t < b →
      BurstCall rom (x t) (x (t+1)) (v t) (v (t+1)) (f t) (f (t+1)) (t+1 = b)

/-- The push direction suffices even when the impact pixel is
unknown. Only the overall drift deadlines are used. -/
theorem PushChain.limit (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (path : PushChain rom x a b) :
    ∀ t, a+1 ≤ t → t < b → x (t+1)-x t ≤ 256 := by
  obtain ⟨v,f,start,moves⟩ := path
  have steps : BurstSteps x v f (a+1) b :=
    fun t lo hi ↦ ((moves t lo hi).details movement wall).2.2
  intro t lo hi
  apply Int.le_of_not_gt
  intro fast
  obtain ⟨release,stop⟩ := ((moves (b-1) (by omega) (by omega)).details movement wall).2.1 (by omega)
  rw [show b-1+1 = b by omega] at stop
  have time := (shortlist candidate opening).1
  have budget := (schedule candidate opening).2.1
  unfold slip at budget
  have cost := steps.burst start stop (by omega) lo hi (by omega)
  have late : a+1+9 ≤ t := by
    apply Nat.le_of_not_gt
    intro early
    have := steps.early (Nat.le_refl _) start
      (by omega : a+1+(t-(a+1)) < b) (by omega)
    rw [show a+1+(t-(a+1)) = t by omega] at this
    omega
  obtain ⟨reset,retained,_⟩ := steps.move (Nat.le_refl _) start
    (by omega : a+1+(t-(a+1)) < b) (by omega)
  rw [show a+1+(t-(a+1)) = t by omega] at reset retained
  have big : 4352 ≤ v (t+1) := by omega
  have last : t+1 < b-1 := by
    by_cases eq : t+1 = b
    · rw [eq] at big; omega
    by_cases prior : t+1 = b-1
    · rw [prior] at big; omega
    omega
  have len : b = a+13 := by omega
  rw [show b-1 = a+1+11 by omega] at release
  have brake := ((moves (a+1+10) (by omega) (by omega)).details movement wall).1
  have := steps.twelve start stop (by omega) lo hi (by omega) release brake
  have := (schedule candidate opening).1
  unfold slip at *
  omega

theorem PushChain.cap (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (_left : 466*256 ≤ x (a+1)) (_right : x (a+1) < 469*256)
    (path : PushChain rom x a b) :
    ∀ t, a+1 ≤ t → t < b → x (t+1)-x t ≤ 256 := by
  exact path.limit movement wall candidate opening

/-- An observed cap or the movement and correction calls that imply it. -/
def DriftEvidence (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  (∀ t, a+1 ≤ t → t < b → x (t+1)-x t ≤ 256) ∨ PushChain rom x a b

theorem DriftEvidence.limit (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (evidence : DriftEvidence rom x a b) :
    ∀ t, a+1 ≤ t → t < b → x (t+1)-x t ≤ 256 :=
  evidence.elim id (fun path ↦ path.limit movement wall candidate opening)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.DriftChain.cap
#print axioms Speedrun.Warps.Skid.PushChain.cap
#print axioms Speedrun.Warps.Skid.PushChain.limit
