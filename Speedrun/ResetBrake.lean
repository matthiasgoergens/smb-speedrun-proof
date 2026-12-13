import Speedrun.DriftCount
import Speedrun.PushWindow

namespace Speedrun.Warps.Skid
open Selector Offsets NES World11.Accel

/-- With no skid reset, an ordinary movement call from speed
byte five through ten cannot gain over 64 and clear its speed.
The backward correction would consume the whole raw move. -/
theorem noSkidEntry (code : MotionCode rom) (wall : ImpedeBlock rom)
    (call : BurstCall rom x y v z face next False True)
    (large : x+64 < y) (low : z ≤ 255) (lo : 1280 ≤ v) (hi : v < 2816) :
    PushEntry rom v := by
  obtain ⟨s,reg,f,pad,buttons,raw,w,ready,rfl,rfl,speed,faceEq,input,filtered,spring,
    start,margin,land,table,observed,exit,_,keep⟩ := call
  have bounded := f.base_bounded pad ready
  rw [← speed] at bounded
  have same := speed.trans (keep trivial)
  refine ⟨s,reg,buttons,pad.air,by rw [same],bounded,filtered,land,?_⟩
  obtain ⟨u,step,_,_,result⟩ :=
    motion_recovery code s reg f pad ready speed faceEq input buttons filtered spring land table
  unfold coord at observed start
  rw [result (fun p u g ↦ decide (g = next ∧ p = raw ∧ u.units = w)),
    decide_eq_true_eq,start] at observed
  obtain ⟨rfl,rfl,rfl⟩ := observed
  rw [result (fun _ u _ ↦ decide (u.units ≤ 255)),decide_eq_true_eq]
  apply Int.le_of_not_gt
  intro high
  have := step.gain
  rcases exit.cases wall (by omega) with ⟨_,same⟩ | ⟨_,⟨slow,_⟩|back⟩ <;> omega

/-- Only a large reset immediately following at least four
positive speed bytes needs the no-skid entry observation. -/
def BrakeAtReset (rom : ROM) (x v : Nat → Int) (l b : Nat) :=
  ∀ j, l+4 ≤ j → j < b → LargeReset x v j →
    (∀ i, j-3 ≤ i → i ≤ j → 256 ≤ v i) → 1280 ≤ v j → v j < 2816 →
      PushEntry rom (v j) ∨ ∃ face next,
        BurstCall rom (x j) (x (j+1)) (v j) (v (j+1)) face next False True

theorem BrakeAtReset.quiet (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (entry : BrakeAtReset rom x v (a+1) b)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255) (stop : v b ≤ 255)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (deadline : lost x b ≤ 14096) : ¬ FastFour x v (a+1) b := by
  have pre := candidate.2.2.1 s opening
  have hit := candidate.1.1
  have time := (shortlist candidate opening).1
  have limit := (schedule candidate opening).2.1
  unfold lost at pre deadline
  unfold slip at limit
  have budget : 256*((b : Int)-a-1)-(x b-x (a+1)) ≤ 911 := by
    by_cases early : a ≤ 199 <;> omega
  have cap (t : Nat) (lo : a+1 ≤ t) (hi : t < b) : x (t+1)-x t ≤ 256 := by
    apply Int.le_of_not_gt
    intro fast
    have := steps.burst start stop (by omega) lo hi (by omega)
    omega
  have travel (i j : Nat) (lo : a+1 ≤ i) (ord : i ≤ j) (hi : j ≤ b) :
      x j-x i ≤ 256*((j : Int)-i) := by
    induction ord with
    | refl => omega
    | @step j h ih =>
      change i ≤ j at h
      have := cap j (by omega) (by omega)
      have := ih (by omega)
      rw [Nat.succ_eq_add_one]
      omega
  rintro ⟨t,lo,hi,fast,positive⟩
  obtain ⟨i,first,before,slow,above⟩ := lastBelow (z := 256)
    (by omega : a+1 ≤ t-3) (by omega : v (a+1) < 256)
  have four := steps.run first (by omega) (by omega : i+4 ≤ b) (by decide) (by
    intro j low high
    by_cases early : j ≤ t-3
    · exact above j low early
    exact positive j (by omega) (by omega))
  rw [show BurstSteps.distance 4 = 304 by decide] at four
  have beforeRun := travel (a+1) i (by omega) first (by omega)
  obtain ⟨r,after,finish,reset,pos⟩ := BurstSteps.firstSlow (by omega : t+1 ≤ b) stop
  have last := positive (t+1) (by omega) (by omega)
  have late : t+1 < r := by
    by_cases eq : t+1 = r
    · rw [eq] at last
      omega
    omega
  let j := r-1
  have eq : j+1 = r := by unfold j; omega
  rw [← eq] at reset
  have afterRun := travel (j+1) b (by omega) (by omega) (by omega)
  have high : x j+64 < x (j+1) := by
    have := travel (i+4) j (by omega) (by omega) (by omega)
    omega
  have below : v j < 2816 := by
    apply Int.lt_of_not_ge
    intro speed
    have rest := travel (i+4) b (by omega) (by omega) (by omega)
    have length : j-(a+1) ≤ 11 := by omega
    have back := (steps.move (Nat.le_refl _) start
      (by omega : a+1+(j-(a+1)) < b) (by omega)).2.2
    rw [show a+1+(j-(a+1)) = j by omega] at back
    have := back reset speed
    unfold BurstSteps.ceiling at this
    omega
  have low : v j < 1280 := by
    apply Int.lt_of_not_ge
    intro speed
    have proof := (entry j (by omega) (by omega) ⟨reset,high⟩ (by
      intro q left right
      by_cases prior : q ≤ t+1
      · exact positive q (by omega) prior
      exact pos q (by omega) (by omega)) speed below)
    have push : PushEntry rom (v j) := by
      rcases proof with direct | ⟨_,_,call⟩
      · exact direct
      exact noSkidEntry motion wall call high reset speed below
    have := push.slow motion
    omega
  have prev := (steps (j-1) (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at prev
  obtain ⟨_,_,_,move,_⟩ := prev
  have small := move (pos j (by omega) (by omega))
  have smallBound : x j - x (j-1) ≤ 64 := by omega
  have separate : t+1 < j := by
    by_cases same : t+1 = j
    · rw [← same,show t+1-1 = t by omega] at smallBound
      omega
    omega
  have := travel (i+4) (j-1) (by omega) (by omega) (by omega)
  have := cap j (by omega) (by omega)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BrakeAtReset.quiet
