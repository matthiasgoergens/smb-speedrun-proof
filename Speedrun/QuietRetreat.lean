import Speedrun.ResetRetreat
import Speedrun.DriftAverage

namespace Speedrun.Warps.Skid
open Offsets

/-- A four-speed run anywhere costs at least 528, including when
the drift ends at speed and the last moves exceed one pixel. -/
theorem BurstSteps.fastCost (steps : BurstSteps x v f l b) (start : v l ≤ 255)
    (time : b-l ≤ 15) (fast : FastFour x v l b) :
    x b - x l ≤ 256*((b:Int)-l) - 528 := by
  obtain ⟨t,lo,hi,_,pos⟩ := fast
  have blocks (q : Nat) (after : t < q) (endpt : q ≤ b) :
      x q - x l ≤ 256*((q:Int)-l) - 528 := by
    induction q using Nat.strongRecOn with
    | ind q ih =>
      obtain ⟨p,left,right,low,above⟩ := lastBelow (z:=256) (by omega : l ≤ q-1)
        (by omega : v l < 256)
      let k := q-1-p
      have eq : p+k = q-1 := by unfold k; omega
      have run := steps.run left (by omega) (by omega : p+k ≤ b) (by omega)
        (fun j h u ↦ above j h (by omega))
      have speed := (steps.speed left (by omega) (by omega : p+(k+1) ≤ b) (by omega)).1
      obtain ⟨stop,move,_⟩ := steps.move left (by omega) (by omega : p+k < b) (by omega)
      rw [show p+(k+1)=q by omega] at speed
      rw [show p+k+1=q by omega,eq] at move stop
      rw [eq] at run
      have last : x q-x (q-1) ≤ max 256 (16*(ceiling (k+1)/256)) := by
        by_cases reset : v q ≤ 255
        · exact Int.le_trans (stop reset) (by omega)
        have := move (by omega)
        omega
      clear move stop speed
      have table : ∀ n : Fin 15, distance n.val + max 256 (16*(ceiling (n.val+1)/256)) ≤
          256*((n.val:Int)+1) - (if 3 ≤ n.val then 528 else 0) := by decide
      have cost := table ⟨k,by omega⟩
      dsimp only at cost
      by_cases late : t < p
      · have := ih p (by omega) late (by omega)
        split at cost <;> omega
      have pre := steps.average start (by omega : l+(p-l) ≤ b) (by omega)
      rw [show l+(p-l)=p by omega] at pre
      have span : 3 ≤ k := by
        apply Nat.le_of_not_gt
        intro small
        have := pos p (by omega) (by omega)
        omega
      rw [ite_eq_left span] at cost
      omega
  exact blocks b hi (Nat.le_refl _)

/-- A wall correction cannot hide a long acceleration. Charge the
entire run from the last slow speed including the correction. -/
theorem BackMove.net (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (time : b-(a+1) ≤ 15) (budget : slip x a b ≤ 927)
    (clock : 384*((b:Int)-a-1) + slip x a b ≤ 6048)
    (lo : a+1 ≤ d) (hi : d < b) (back : BackMove x v d) :
    x (d+1) - x d ≤ -160 ∧ (v d ≤ 255 ∨ 672 ≤ slip x a b) := by
  obtain ⟨p,left,right,low,above⟩ := lastBelow (z:=256) lo (by omega : v (a+1) < 256)
  have pre := steps.average start (by omega : a+1+(p-(a+1)) ≤ b) (by omega)
  rw [show a+1+(p-(a+1)) = p by omega] at pre
  have suffixSteps : BurstSteps x v f (d+1) b := fun j l h ↦ steps j (by omega) h
  have post := suffixSteps.average back.1 (by omega : d+1+(b-(d+1)) ≤ b) (by omega)
  rw [show d+1+(b-(d+1)) = b by omega] at post
  let k := d-p
  have eq : p+k = d := by unfold k; omega
  have speed := (steps.speed left (by omega) (by omega : p+k ≤ b) (by omega)).1
  have run := steps.run left (by omega) (by omega : p+k ≤ b) (by omega)
    (fun j l h ↦ above j l (by omega))
  rw [eq] at speed run
  have move := back.2
  have cap : x (d+1)-x d ≤ 16*((BurstSteps.ceiling k+456)/256)-256 := by
    unfold BurstSteps.ceiling at *
    omega
  clear move
  by_cases early : k ≤ 2
  · unfold BurstSteps.ceiling at cap
    unfold slip
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with h | h | h
    · rw [show p = d by omega] at low
      omega
    · rw [h,show BurstSteps.distance 1 = 32 by decide] at run
      omega
    · rw [h,show BurstSteps.distance 2 = 96 by decide] at run
      omega
  have table : ∀ n : Fin 15, 3 ≤ n.val →
      BurstSteps.distance n.val + 16*((BurstSteps.ceiling n.val+456)/256)-256 ≤
        256*((n.val:Int)+1) - (if n.val = 14 then 784 else 928) := by decide
  have cost := table ⟨k,by omega⟩ (by omega : 3 ≤ k)
  dsimp only at cost
  unfold slip at clock budget
  split at cost <;> omega

theorem BurstSteps.retreatQuiet (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (time : b-(a+1) ≤ 15) (budget : slip x a b ≤ 927)
    (lo : a+1 ≤ d) (hi : d < b) (slow : v (d+1) ≤ 255) (drop : x (d+1)-x d ≤ -160) :
    ¬ FastFour x v (a+1) b := by
  rintro ⟨t,l,h,gain,pos⟩
  have suffixSteps : BurstSteps x v f (d+1) b := fun j l h ↦ steps j (by omega) h
  unfold slip at budget
  by_cases prior : t < d
  · have prefixSteps : BurstSteps x v f (a+1) d := fun j l h ↦ steps j l (by omega)
    have pre := prefixSteps.fastCost start (by omega) ⟨t,l,prior,gain,pos⟩
    have post := suffixSteps.average slow (by omega : d+1+(b-(d+1)) ≤ b) (by omega)
    rw [show d+1+(b-(d+1)) = b by omega] at post
    omega
  have later : d+1+3 ≤ t := by
    apply Nat.le_of_not_gt
    intro short
    have := pos (d+1) (by omega) (by omega)
    omega
  have pre := steps.average start (by omega : a+1+(d-(a+1)) ≤ b) (by omega)
  rw [show a+1+(d-(a+1)) = d by omega] at pre
  have post := suffixSteps.fastCost slow (by omega) ⟨t,later,h,gain,pos⟩
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.fastCost
#print axioms Speedrun.Warps.Skid.BackMove.net
#print axioms Speedrun.Warps.Skid.BurstSteps.retreatQuiet
