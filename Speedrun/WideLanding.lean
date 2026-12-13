import Speedrun.EarlyLanding

namespace Speedrun.Warps.Skid
open Selector WorldStore

/-- A side collision on drift moves two through nine. At the next move
check only an advance of more than 64 subpixels. A fresh jump need only
carry its first vertical update to the foot test. -/
def WideLanding (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ v f d raw w h, v (a+1) ≤ (255 : Int) ∧ BurstSteps x v f (a+1) b ∧
    a+2 ≤ d ∧ d ≤ a+9 ∧ d+1 < b ∧
    JumpMotion rom (x d) raw (v d) w ∧
    JumpSide rom raw w (x (d+1)) (v (d+1)) h ∧ 72 ≤ h ∧ h < 184 ∧
    (w < 0 → BeforeLanding rom (x (d-1)) (x d) (v (d-1)) w) ∧
    (x (d+1)+64 < x (d+2) → RapidChoice rom (x (d+1)) (x (d+2))
      (∃ z, FootPass rom z ∧ (FreshJump rom 1 z ∨
        ∃ y, OffsetPass rom y ∧ RestartProbe rom 1 y z)))

/-- If the next movement is small and the landing makes no progress,
every earlier movement must have reset speed. -/
private theorem beforeWide (steps : BurstSteps x v f (a+1) b)
    (slow : v (a+1) ≤ 255) (cost : slip x a b ≤ 511) (time : b-(a+1) ≤ 15)
    (quiet : ¬ FastFour x v (a+1) b) (finish : d+1 < b)
    (stuck : x (d+1) ≤ x d) (small : x (d+2) ≤ x (d+1)+64)
    (t : Nat) (lo : a+1 ≤ t) (hi : t < d) : LargeReset x v t := by
  have := steps.interval slow time quiet (Nat.le_refl _) lo (by omega)
  have := steps.interval slow time quiet (by omega : a+1 ≤ t+1) hi (by omega)
  have := steps.interval slow time quiet (by omega : a+1 ≤ d+2) finish (Nat.le_refl _)
  unfold slip at cost
  have := (steps.looseMoves slow (by omega) time (by omega) t lo (by omega)).2
  unfold LargeReset
  omega

theorem WideLanding.excluded (code : DriftCode rom)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (cost : slip x a b ≤ 511) (time : b-(a+1) ≤ 15)
    (path : WideLanding rom x a b) : False := by
  obtain ⟨v,f,d,raw,w,h,slow,steps,lo,hi,finish,move,side,top,bottom,link,reply⟩ := path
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
  obtain ⟨pos,gain,margin,_⟩ := move.stripRange code.pair.movement low high
  have effect := side.effect code.pair.wall code.loop code.column code.strip top bottom
    margin (by omega)
  have stuck : x (d+1) ≤ x d := by omega
  have tail := steps.interval slow time quiet (by omega : a+1 ≤ d+2) finish (Nat.le_refl _)
  have large : x (d+1)+64 < x (d+2) := by
    apply Int.lt_of_not_ge
    intro small
    have other := beforeWide steps slow cost time quiet finish stuck small
    obtain ⟨speed,advance⟩ := other (d-1) (by omega) (by omega)
    rw [show d-1+1=d by omega] at speed advance
    rcases effect with ⟨neg,_⟩ | ⟨_,back,_⟩
    · have stopped : v (d-1) ≤ 255 := by
        by_cases first : d-1 = a+1
        · rwa [first]
        have := (other (d-2) (by omega) (by omega)).1
        rwa [show d-2+1=d-1 by omega] at this
      exact (Int.not_lt.mpr ((link neg).forward code.pair stopped advance high)) neg
    unfold slip at cost
    omega
  have next := steps.interval slow time quiet (Nat.le_refl _) (by omega : a+1 ≤ d+2) finish
  unfold slip at cost
  obtain ⟨z,foot,jump | ⟨y,offset,restart⟩⟩ := (reply large).required code.pair.movement
    code.pair.wall code.loop code.column code.strip (by omega) (by omega) (by omega)
  · exact (Int.not_lt.mpr (foot.down code.gate)) (jump.rising code (by decide))
  have down := foot.down code.gate
  have band := offset.band code.offset
  rcases restart with ⟨height,base,state,eq,land⟩ | ground | ⟨k,c,u,_,le,init,step,rfl⟩
  · have := (land.result code.pair.snap).1
    omega
  · have := ground.aligned code.pair.snap code.pair.wall
    omega
  have := risingEight c u init step (by omega)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.WideLanding.excluded
