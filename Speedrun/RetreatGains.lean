import Speedrun.RetreatPattern

namespace Speedrun.Warps.Skid
open Offsets

private theorem threeLoss (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (time : b-(a+1) ≤ 15) (quiet : ¬ FastFour x v (a+1) b)
    (lo : a+1 ≤ r) (mid : r < s) (late : s < t) (hi : t < b) :
    768 - (x (r+1)-x r) - (x (s+1)-x s) - (x (t+1)-x t) ≤ slip x a b := by
  have pre := steps.interval start time quiet (Nat.le_refl _) lo (by omega)
  have one := steps.interval start time quiet (by omega : a+1 ≤ r+1) mid (by omega)
  have two := steps.interval start time quiet (by omega : a+1 ≤ s+1) late (by omega)
  have post := steps.interval start time quiet (by omega : a+1 ≤ t+1) hi (Nat.le_refl _)
  unfold slip
  omega

theorem BackMove.progress (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (time : b-(a+1) ≤ 15) (budget : slip x a b ≤ 767)
    (clock : 384*((b:Int)-a-1) + slip x a b ≤ 6048)
    (lo : a+1 ≤ d) (hi : d < b) (back : BackMove x v d)
    (miss : Miss x v (a+1) b d i) :
    x (i+1)-x i ≤ 64 ∧ x (d+1)-x d + (x (i+1)-x i) ≤ -160 ∧
    ∀ t, a+1 ≤ t → t < b → t ≠ d → t ≠ i →
      LargeReset x v t ∧ 928 - slip x a b ≤ x (t+1)-x t := by
  obtain ⟨_,unique⟩ := back.pattern steps start time budget clock lo hi miss
  have quiet := steps.retreatQuiet start time (by omega) lo hi back.1
    (back.net steps start time (by omega) clock lo hi).1
  have resets (t : Nat) (l : a+1 ≤ t) (h : t < b) (ne : t ≠ d) (other : t ≠ i) :
      LargeReset x v t := by
    apply Classical.byContradiction
    exact fun no ↦ other (unique t ⟨l,h,ne,no⟩)
  obtain ⟨first,last,diff,absent⟩ := miss
  have slow (t : Nat) (l : a+1 ≤ t) (h : t < b) (other : t ≠ i+1) : v t ≤ 255 := by
    by_cases init : t = a+1
    · rwa [init]
    by_cases hit : t = d+1
    · rw [hit]; exact back.1
    have := (resets (t-1) (by omega) (by omega) (by omega) (by omega)).1
    rwa [show t-1+1=t by omega] at this
  obtain ⟨w,step,out,move,_⟩ := steps i first last
  have := slow i first last (by omega)
  have := step.gain
  have cap : v (i+1) ≤ 711 := by omega
  have small : x (i+1)-x i ≤ 64 := by
    by_cases low : v (i+1) ≤ 255
    · exact Int.le_of_not_gt (fun h ↦ absent ⟨low,by omega⟩)
    have := move (by omega)
    omega
  have pair : x (d+1)-x d + (x (i+1)-x i) ≤ -160 := by
    have := back.2
    by_cases next : d = i+1
    · have vd : v d = v (i+1) := congrArg v next
      by_cases pos : 256 ≤ v (i+1)
      · have gain := move pos
        omega
      omega
    have := slow d lo hi next
    omega
  refine ⟨small,pair,?_⟩
  intro t l h ne other
  refine ⟨resets t l h ne other,?_⟩
  have charge := fun {r s t} ↦ threeLoss steps start time quiet (r:=r) (s:=s) (t:=t)
  by_cases order : d < i
  · by_cases early : t < d
    · have := charge l early order last
      omega
    by_cases late : i < t
    · have := charge lo order late h
      omega
    have := charge lo (by omega : d < t) (by omega : t < i) last
    omega
  by_cases early : t < i
  · have := charge l early (by omega : i < d) hi
    omega
  by_cases late : d < t
  · have := charge first (by omega : i < d) late h
    omega
  have := charge first (by omega : i < t) (by omega : t < d) hi
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BackMove.progress
