import Speedrun.LandingBreak

namespace Speedrun.Warps.Skid
open Selector

/-- A side collision on drift moves two through nine. Only the
previous move and the mask link matter if the adder moved left.
No restrictions on the subsequent jump or head collision. -/
def EarlyLanding (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ v f d raw w h, v (a+1) ≤ (255 : Int) ∧ BurstSteps x v f (a+1) b ∧
    a+2 ≤ d ∧ d ≤ a+9 ∧ d < b ∧
    JumpMotion rom (x d) raw (v d) w ∧
    JumpSide rom raw w (x (d+1)) (v (d+1)) h ∧ 72 ≤ h ∧ h < 184 ∧
    (w < 0 → BeforeLanding rom (x (d-1)) (x d) (v (d-1)) w)

theorem EarlyLanding.project (code : WorldStore.DriftCode rom)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (cost : slip x a b ≤ 463) (time : b-(a+1) ≤ 15)
    (path : EarlyLanding rom x a b) : LandingBreak rom x a b := by
  obtain ⟨v,f,d,raw,w,h,slow,steps,lo,hi,finish,move,side,top,bottom,link⟩ := path
  have quiet : ¬ FastFour x v (a+1) b := by
    intro fast
    have := steps.fastCost slow time fast
    unfold slip at cost
    omega
  have pre := steps.interval slow time quiet (Nat.le_refl _) (by omega : a+1 ≤ d) (by omega)
  have post := steps.interval slow time quiet (by omega : a+1 ≤ d) (by omega) (Nat.le_refl _)
  have low : 465*256 ≤ x d := by unfold slip at cost; omega
  have high : x d < 477*256 := by omega
  have cap := (steps.speed (Nat.le_refl _) slow (by omega : a+1+(d-(a+1)) ≤ b) (by omega)).1
  rw [show a+1+(d-(a+1)) = d by omega] at cap
  unfold BurstSteps.ceiling at cap
  obtain ⟨pos,gain,_⟩ := move.stripRange code.pair.movement low high
  have edge : raw < 478*256 := by omega
  exact ⟨cost,time,v,f,d,slow,steps,by omega,finish,.inr
    ⟨low,high,raw,w,h,move,side,top,bottom,edge,fun neg ↦ .inl ⟨lo,link neg⟩⟩⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.EarlyLanding.project
