import Speedrun.ReleaseSide

namespace Speedrun.Warps.Skid
open Selector World11.Jump

/-- The first eight gravity updates preserve negative vertical speed
for all ordinary launch classes, even if A is released immediately. -/
theorem risingEight (c : Class) (v : Nat → Int) (init : v 0 = World11.Jump.launch c)
    (step : ∀ k < n, v (k+1) ≤ v k + gravity c k) (time : n ≤ 8) : v n < 0 := by
  have bound : v n ≤ (World11.Jump.envelope c n).2 := by
    induction n with
    | zero => simp [World11.Jump.envelope,init]
    | succ k ih =>
      have := ih (fun j h ↦ step j (by omega)) (by omega)
      have := step k (by omega)
      simp only [World11.Jump.envelope]
      omega
  have test : ∀ j : Fin 9, (World11.Jump.envelope c j.val).2 < 0 := by cases c <;> decide
  exact Int.lt_of_le_of_lt bound (test ⟨n,by omega⟩)

/-- A takeoff before the overhead brick. Vertical evidence is only
requested for a positive correction through the feet. The motion
calls may lose progress or speed at every update. -/
def EarlyTakeoff (rom : ROM) (x : Nat → Int) (d b : Nat) :=
  x d ≤ 473*256 ∧ StripCode rom ∧
  ∃ raw, RiseCalls rom x raw (d-1) (min 8 (b-d)) ∧
    ∀ k < min 8 (b-d), raw k < x (d+k+1) →
      (∃ s h, 72 ≤ h ∧ h < 184 ∧
        SidePass rom (raw k) (x (d+k+1)) (sideColumn s (raw k/256).toNat h)) ∨
      ∃ c, ∃ v : Nat → Int, v 0 = World11.Jump.launch c ∧
        (∀ j < k+1, v (j+1) ≤ v j + gravity c j) ∧ FootPass rom (v (k+1))

theorem EarlyTakeoff.travel (code : PairCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom)
    (launch : EarlyTakeoff rom x d b) (start : 1 ≤ d)
    (after : ∀ t, d ≤ t → t ≤ b → 469*256 ≤ x t)
    (cap : ∀ t, d ≤ t → t < b → x (t+1)-x t ≤ 256) :
    ∀ j ≤ min 8 (b-d), x (d+j) - x d ≤ riseTravel j := by
  obtain ⟨near,strip,raw,calls,contacts⟩ := launch
  have eq : d-1+1 = d := by omega
  have plain (j : Nat) (time : j ≤ min 8 (b-d)) :
      ∀ k < j, x (d+k+1) ≤ raw k := by
    induction j with
    | zero => intros; omega
    | succ j ih =>
      have prior := ih (by omega)
      intro k h
      by_cases early : k < j
      · exact prior k early
      have same : k = j := by omega
      subst k
      apply Int.le_of_not_gt
      intro advance
      rcases contacts j time advance with ⟨s,h,lo,hi,side⟩ | ⟨c,v,init,step,foot⟩
      · have prefixCalls : RiseCalls rom x raw (d-1) j := by
          obtain ⟨v,init,moves⟩ := calls
          exact ⟨v,init,fun i a ↦ moves i (by omega)⟩
        have travel := prefixCalls.travel code.movement (by omega) (by rw [eq]; exact prior)
        rw [eq] at travel
        have limit : riseTravel j ≤ 800 :=
          (by decide : ∀ i : Fin 8, riseTravel i.val ≤ 800) ⟨j,by omega⟩
        have := cap (d+j) (by omega) (by omega)
        have := after (d+j+1) (by omega) (by omega)
        obtain ⟨pos,fail⟩ := side.left code.wall loop advance
        by_cases first : (raw j/256).toNat < 474
        · rw [column s _ h (by omega) first lo hi] at fail
          contradiction
        rw [strip s _ h (by omega) (by omega) lo hi] at fail
        contradiction
      exact (Int.not_lt_of_ge (foot.down gate)) (risingEight c v init step (by omega))
  intro j time
  have partialCalls : RiseCalls rom x raw (d-1) j := by
    obtain ⟨v,init,moves⟩ := calls
    exact ⟨v,init,fun k h ↦ moves k (by omega)⟩
  have := partialCalls.travel code.movement (by omega) (by rw [eq]; exact plain j time)
  rwa [eq] at this

/-- Even if the drift before crossing 469 was arbitrarily fast, a
competitive release beyond 477 cannot lose four pixels from here.
For a late crossing the absolute deadline suffices. -/
theorem lastCrossingLoss (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (start : a+1 ≤ i) (before : x i < 469*256) :
    256*((b : Int)-i) - (x b - x i) < 1024 := by
  apply Int.lt_of_not_ge
  intro lostFour
  obtain ⟨early,_,_,_,_,_,cases⟩ := (schedule candidate opening).2.2 left right
  by_cases first : i = a+1
  · subst i
    have := cases (by unfold slip; omega)
    omega
  have post := candidate.2.1
  obtain ⟨_,_,_,_,_,_,_,_,v,f,r,_⟩ := candidate.1
  have loss := (Offsets.pairedRecovery r).2
  unfold Offsets.lost at post loss
  omega

theorem windowLoss (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (start : a+1 ≤ i) (before : x i < 469*256) (walk : i ≤ d) (order : d ≤ e)
    (finish : e ≤ b) (cap : ∀ t, i ≤ t → t < b → x (t+1)-x t ≤ 256) :
    256*((e : Int)-d) - (x e - x d) < 1024 := by
  have travel (l j : Nat) (first : i ≤ l) (le : l ≤ j) (h : j ≤ b) :
      x j - x l ≤ 256*((j : Int)-l) := by
    induction le with
    | refl => omega
    | @step j le ih =>
      change l ≤ j at le
      have := ih (by omega)
      have := cap j (by omega) h
      rw [Nat.succ_eq_add_one]
      omega
  have := travel i d (by omega) walk (by omega)
  have := travel e b (by omega) finish (by omega)
  have := lastCrossingLoss candidate opening left right far start before
  omega

theorem EarlyTakeoff.excluded (code : PairCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (start : a+1 ≤ i) (before : x i < 469*256) (walk : i ≤ d) (time : d < b)
    (after : ∀ t, d ≤ t → t ≤ b → 469*256 ≤ x t)
    (cap : ∀ t, i ≤ t → t < b → x (t+1)-x t ≤ 256)
    (launch : EarlyTakeoff rom x d b) : False := by
  have travel := launch.travel code loop column gate (by omega) after
    (fun t l h ↦ cap t (by omega) h)
  have enough : d+8 ≤ b := by
    apply Nat.le_of_not_gt
    intro short
    have := travel (b-d) (by omega)
    rw [show d+(b-d) = b by omega] at this
    have bound : riseTravel (b-d) ≤ 800 :=
      (by decide : ∀ i : Fin 8, riseTravel i.val ≤ 800) ⟨_,by omega⟩
    have := launch.1
    omega
  have loss := travel 8 (by omega)
  rw [show riseTravel 8 = 1024 by decide] at loss
  have := windowLoss candidate opening left right far start before walk (by omega) enough cap
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.lastCrossingLoss
#print axioms Speedrun.Warps.Skid.EarlyTakeoff.excluded
