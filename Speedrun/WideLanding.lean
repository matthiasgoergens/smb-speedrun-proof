import Speedrun.EarlyLanding
import Speedrun.GateSpan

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

/-- A negative adder spends at least 272 subpixels. If the next
move gains at most 64, all moves before landing must gain at least
49, so none can finish with a positive speed byte. -/
private theorem beforeWide (steps : BurstSteps x v f (a+1) b)
    (slow : v (a+1) ≤ 255) (cost : slip x a b ≤ 671) (cap : DriftCapAt x a b)
    (lo : a+2 ≤ d) (finish : d+1 < b)
    (drop : x (d+1) ≤ x d-16) (small : x (d+2) ≤ x (d+1)+64) :
    v (d-1) ≤ 255 ∧ x (d-1)+32 < x d := by
  have tail := driftSegment cap (p := d+2) (q := b) (by omega) finish (by omega)
  have fast (t : Nat) (l : a+1 ≤ t) (h : t < d) : x t+32 < x (t+1) := by
    have := driftSegment cap (p := a+1) (q := t) (by omega) l (by omega)
    have := driftSegment cap (p := t+1) (q := d) (by omega) h (by omega)
    unfold slip at cost
    omega
  have reset (t : Nat) (l : a+1 ≤ t) (h : t ≤ d) : v t ≤ 255 := by
    induction l with
    | refl => exact slow
    | @step t l ih =>
      have prior := ih (by omega)
      have := fast t l h
      obtain ⟨w,step,out,move,_⟩ := steps t l (by omega)
      have := step.gain
      rw [Nat.succ_eq_add_one]
      omega
  have last := fast (d-1) (by omega) (by omega)
  rw [show d-1+1=d by omega] at last
  exact ⟨reset _ (by omega) (by omega),last⟩

theorem WideLanding.capped (code : DriftCode rom)
    (left : 465*256 ≤ x (a+1) + 256 - slip x a b) (right : x (a+1) < 469*256)
    (cost : slip x a b ≤ 671) (bound : DriftCapAt x a b)
    (path : WideLanding rom x a b) : False := by
  obtain ⟨v,f,d,raw,w,h,slow,steps,lo,hi,finish,move,side,top,bottom,link,reply⟩ := path
  have pre := driftSegment bound (p := a+1) (q := d) (by omega) (by omega) (by omega)
  have post := driftSegment bound (p := d) (q := b) (by omega) (by omega) (by omega)
  have low : 465*256 ≤ x d := by unfold slip at cost left; omega
  have high : x d < 477*256 := by omega
  have cap := (steps.speed (Nat.le_refl _) slow (by omega : a+1+(d-(a+1)) ≤ b) (by omega)).1
  rw [show a+1+(d-(a+1)) = d by omega] at cap
  unfold BurstSteps.ceiling at cap
  obtain ⟨pos,gain,margin,_⟩ := move.stripRange code.pair.movement low high
  have effect := side.effect code.pair.wall code.loop code.column code.strip top bottom
    margin (by omega)
  have tail := driftSegment bound (p := d+2) (q := b) (by omega) finish (by omega)
  have large : x (d+1)+64 < x (d+2) := by
    apply Int.lt_of_not_ge
    intro small
    rcases effect with ⟨neg,same,_⟩ | ⟨_,back,clear⟩
    · obtain ⟨stopped,advance⟩ := beforeWide steps slow cost bound lo finish (by omega) small
      exact (Int.not_lt.mpr ((link neg).forward code.pair stopped advance high)) neg
    -- A backward correction costs 480 through landing, leaving
    -- too little slack for a second move losing 192.
    have init : BurstSteps x v f (a+1) (d+1) := fun i l r ↦ steps i l (by omega)
    unfold slip at cost
    have quiet : ¬ FastFour x v (a+1) (d+1) := by
      intro fast
      have := init.fastCost slow (by omega) fast
      omega
    have := init.backCost slow (by omega) quiet (Nat.le_refl _) (by omega : a+1 ≤ d)
      (by omega) slow (by unfold BackMove; omega)
    omega
  have next := driftSegment bound (p := a+1) (q := d+2) (by omega) (by omega) finish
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

theorem WideLanding.excluded (code : DriftCode rom)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (cost : slip x a b ≤ 511) (time : b-(a+1) ≤ 15)
    (path : WideLanding rom x a b) : False := by
  apply path.capped code (by omega) right (by omega)
  obtain ⟨v,f,d,_,_,_,slow,steps,lo,_,finish,_⟩ := path
  exact fun t l h ↦ (steps.looseMoves slow (by omega) time
    (by unfold slip at cost; omega) t l h).1

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.WideLanding.capped
#print axioms Speedrun.Warps.Skid.WideLanding.excluded
