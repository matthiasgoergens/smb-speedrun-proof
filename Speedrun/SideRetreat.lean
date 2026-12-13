import Speedrun.JumpSide
import Speedrun.RetreatBump

namespace Speedrun.Warps.Skid
open Selector

/-- Either the raw or the outgoing horizontal speed can establish
that the right-wall path actually subtracted one pixel. -/
def SideRetreat (rom : ROM) (x v : Nat → Int) (d : Nat) :=
  StripCode rom ∧ 469*256 ≤ x d ∧ x d < 476*256 ∧
  ∃ raw w h, JumpMotion rom (x d) raw (v d) w ∧
    JumpSide rom raw w (x (d+1)) (v (d+1)) h ∧
    72 ≤ h ∧ h < 184 ∧ raw < 478*256 ∧ (0 ≤ w ∨ 0 ≤ v (d+1))

theorem SideRetreat.back (code : PairCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (path : SideRetreat rom x v d) : BackMove x v d := by
  obtain ⟨strip,lo,hi,raw,w,h,motion,side,top,bottom,right,sign⟩ := path
  obtain ⟨pos,gain,left,_⟩ := motion.range code.movement lo hi
  have := side.effect code.wall loop column strip top bottom left right
  unfold BackMove
  omega

/-- Two actual wall calls suffice without any condition on the
vertical motion in between or the contacts on other updates. -/
theorem TwoBacks.ofSides (code : PairCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (lo : l ≤ d) (order : d < e) (hi : e < b)
    (one : SideRetreat rom x v d) (two : SideRetreat rom x v e) :
    TwoBacks x v l b :=
  ⟨d,e,lo,order,hi,one.back code loop column,two.back code loop column⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.TwoBacks.ofSides
