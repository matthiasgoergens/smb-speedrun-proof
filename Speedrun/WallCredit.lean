import Speedrun.WallClock

namespace Speedrun.Warps.Skid.Draw
open Selector

/-- Charge the full scroll on a stall, except when an idle parser
has less than 32 pixels to spend. Each task can service four pixels.
Count any lost credit separately, even during a charged stall. -/
def charge (old task remainder scroll : Nat) :=
  if old = task then
    if task = 0 ∧ remainder < 32 then 0 else scroll
  else scroll - 4

/-- Projection of a frame sequence at the gate. The second branch
starts a new batch. Allow scroll of any size and arbitrary stalls. -/
inductive Service : Nat → Nat → Nat → Nat → Prop
  | load : Service 0 0 0 0
  | frame (prev : Service r t lost cost) (scroll k : Nat)
      (step : (t = u ∧ b+k = r+scroll) ∨
        (t = 0 ∧ u = 7 ∧ b+32+k = r+scroll) ∨
        (t = u+1 ∧ b+k = r+scroll)) :
      Service b u (lost+k) (cost+charge t u b scroll)

theorem Service.bound (seq : Service r t lost cost) :
    r + 4*t ≤ 31 + cost := by
  induction seq with
  | load => decide
  | frame _ d k step ih =>
    unfold charge
    split
    · split <;> omega
    omega

/-- Supply the scroll cap of the rising arc from the service history
of the same remainder, task and cumulative loss. -/
theorem serviced (seq : Service r t lost cost) (budget : cost+lost ≤ 79)
    (layout : Layout image) (path : Field image edge r lost c t s.ram)
    (left : edge ≤ p) (right : p ≤ edge+255)
    (page : s.ram 0x6d = 1) (pixel : s.ram 0x86 = BitVec.ofNat 8 (p-256))
    (index : s.ram 0xeb = 14) (height : s.ram 0xce = BitVec.ofNat 8 h)
    (foot : h = 168 → s.ram 0x67d = 0xc2 → ∃ v, secondFoot rom (coinEntry v p) = true) :
    Observation rom s p h :=
  ⟨page,pixel,index,height,foot,image,edge,r,lost,c,t,layout,
    .inr ⟨path,left,right,by have := seq.bound; omega⟩⟩

#print axioms Service.bound
#print axioms serviced

end Speedrun.Warps.Skid.Draw
