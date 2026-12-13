import Speedrun.LandingMask
import Speedrun.RestartEnd

namespace Speedrun.Warps.Skid
open Selector

/-- No true backwards correction fits the first two room clocks.
The horizontal speed can have any history allowed by the drift. -/
theorem BurstSteps.noCheapBack (steps : BurstSteps x v f (a+1) b)
    (slow : v (a+1) ≤ 255) (time : b-(a+1) ≤ 15) (cost : slip x a b < 480)
    (lo : a+1 ≤ d) (hi : d < b) (back : BackMove x v d) : False := by
  have quiet : ¬ FastFour x v (a+1) b := by
    intro fast
    have := steps.fastCost slow time fast
    unfold slip at cost
    omega
  have := steps.backCost slow time quiet (Nat.le_refl _) lo hi slow back
  have := steps.interval slow time quiet (by omega : a+1 ≤ d+1) hi (Nat.le_refl _)
  unfold slip at cost
  omega

/-- If the wall leaves leftward motion untouched, at least 272
subpixels have been spent. At most 191 remain for all other moves. -/
theorem BurstSteps.onlyLoss (steps : BurstSteps x v f (a+1) b)
    (slow : v (a+1) ≤ 255) (time : b-(a+1) ≤ 15) (cost : slip x a b ≤ 463)
    (lo : a+1 ≤ d) (hi : d < b) (drop : x (d+1) ≤ x d-16)
    (left : a+1 ≤ t) (right : t < b) (other : t ≠ d) : LargeReset x v t := by
  have quiet : ¬ FastFour x v (a+1) b := by
    intro fast
    have := steps.fastCost slow time fast
    unfold slip at cost
    omega
  have step := (steps.looseMoves slow (by omega) time (by unfold slip at cost; omega)
    t left right).2
  have price (p q : Nat) (l : a+1 ≤ p) (ord : p < q) (r : q < b) :
      49 ≤ (x (p+1)-x p) + (x (q+1)-x q) := by
    have := steps.interval slow time quiet (Nat.le_refl _) l (by omega)
    have := steps.interval slow time quiet (by omega : a+1 ≤ p+1) ord (by omega)
    have := steps.interval slow time quiet (by omega : a+1 ≤ q+1) r (Nat.le_refl _)
    unfold slip at cost
    omega
  unfold LargeReset
  rcases Nat.lt_or_gt_of_ne other with before | after
  · have := price t d left before hi
    omega
  have := price d t lo after right
  omega

/-- Supply the linked side collision at the interruption. If the
speed is negative, link the preceding mask or check the descent
up to one later advance. A head collision may change its initial speed.
A nonnegative speed requires no evidence after the landing. -/
def LandingWall (rom : ROM) (x v : Nat → Int) (a b d : Nat) :=
  465*256 ≤ x d ∧ x d < 477*256 ∧
  ∃ raw w h, JumpMotion rom (x d) raw (v d) w ∧
    JumpSide rom raw w (x (d+1)) (v (d+1)) h ∧
    72 ≤ h ∧ h < 184 ∧ raw < 478*256 ∧
    (w < 0 →
      (a+1 < d ∧ BeforeLanding rom (x (d-1)) (x d) (v (d-1)) w) ∨
      ∃ k, d+1+k < b ∧ (LargeReset x v (d+1+k) →
      ∃ y z : Nat → Int, ∃ row : Int,
        ((4096*row-1024 ≤ y 0 ∧ 13 ≤ z 0 ∧ 5 ≤ k) ∨
         (4096*row-1024 ≤ y 0 ∧ 256 ≤ z 0 ∧ 3 ≤ k) ∨
         (4096*row-1280 ≤ y 0 ∧ 0 ≤ z 0 ∧ 6 ≤ k)) ∧
        (∀ t < k, y t + z t ≤ y (t+1) ∧ min 1024 (z t + 96) ≤ z (t+1)) ∧
        y k < 4096*row+1280 ∧
        (OffsetPass rom (y k) ∨
          (463*256 ≤ x (d+1+k+1) ∧ x (d+1+k+1) < 479*256 ∧
           RapidStep rom (x (d+1+k)) (x (d+1+k+1)) (y k) (z k)))))

theorem LandingWall.excluded (code : WorldStore.DriftCode rom)
    (steps : BurstSteps x v f (a+1) b) (slow : v (a+1) ≤ 255)
    (time : b-(a+1) ≤ 15) (cost : slip x a b ≤ 463) (lo : a+1 ≤ d) (hi : d < b)
    (path : LandingWall rom x v a b d) : False := by
  obtain ⟨left,right,raw,w,h,move,side,top,bottom,edge,bump⟩ := path
  obtain ⟨pos,gain,margin,_⟩ := move.stripRange code.pair.movement left right
  rcases side.effect code.pair.wall code.loop code.column code.strip top bottom margin edge with
    ⟨neg,same,_⟩ | ⟨_,back,clear⟩
  · rcases bump neg with ⟨later,prior⟩ | ⟨k,inside,fall⟩
    · have other (t : Nat) (start : a+1 ≤ t) (before : t < d) :=
        steps.onlyLoss slow time cost lo hi (by omega) start (by omega : t < b) (by omega)
      have prev := (other (d-1) (by omega) (by omega)).2
      rw [show d-1+1=d by omega] at prev
      have stopped : v (d-1) ≤ 255 := by
        by_cases first : d-1 = a+1
        · rwa [first]
        have := (other (d-2) (by omega) (by omega)).1
        rwa [show d-2+1=d-1 by omega] at this
      exact (Int.not_lt.mpr (prior.forward code.pair stopped (by omega) right)) neg
    have reset := steps.onlyLoss slow time cost lo hi (by omega)
      (by omega : a+1 ≤ d+1+k) inside (by omega)
    obtain ⟨y,z,row,start,calls,high,pass⟩ := fall reset
    have band : 1280 ≤ y k%4096 := by
      rcases pass with direct | ⟨l,r,path⟩
      · exact direct.band code.offset
      have := reset.2
      exact (path.foot code.pair.movement code.pair.wall code.loop code.column code.strip
        code.gate code.offset (by omega) l r).2.2
    have reach (n : Nat) (u : Int) (age : n ≤ k) (down : 0 ≤ u) (init : u ≤ z 0) :=
      fallTravel.bound (by omega : 0+n ≤ k) down init (fun t _ lt ↦ calls t lt)
    have := bumpThresholds
    have six : 1280 ≤ fallTravel 6 0 := by decide
    rcases start with four | used | five
    · have := reach 5 13 (by omega) (by omega) (by omega)
      omega
    · have := reach 3 256 (by omega) (by omega) (by omega)
      omega
    have := reach 6 0 (by omega) (by omega) (by omega)
    omega
  exact steps.noCheapBack slow time (by omega) lo hi (by unfold BackMove; omega)

/-- A single linked landing inside the drift suffices. The wall
correction case needs no vertical history before or after impact. -/
def LandingBreak (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  slip x a b ≤ 463 ∧ b-(a+1) ≤ 15 ∧
  ∃ v f d, v (a+1) ≤ (255 : Int) ∧ BurstSteps x v f (a+1) b ∧ a+1 ≤ d ∧ d < b ∧
    (BackMove x v d ∨ LandingWall rom x v a b d)

theorem LandingBreak.excluded (code : WorldStore.DriftCode rom)
    (path : LandingBreak rom x a b) : False := by
  obtain ⟨cost,time,v,f,d,slow,steps,lo,hi,back | side⟩ := path
  · exact steps.noCheapBack slow time (by omega) lo hi back
  exact side.excluded code steps slow time cost lo hi

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.noCheapBack
#print axioms Speedrun.Warps.Skid.BurstSteps.onlyLoss
#print axioms Speedrun.Warps.Skid.LandingWall.excluded
