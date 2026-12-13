import Speedrun.WallClock

namespace Speedrun.Warps.Skid.Draw
open Selector Offsets

/-- A history of camera positions from update 50 up to a probe.
Charge only forward progress in excess of three pixels per update. -/
inductive Camera (x : Nat → Int) : Nat → Nat → Nat → Prop
  | start {edge : Nat} (visible : (edge : Int) ≤ x 50 / 256) : Camera x 50 edge 0
  | step (prev : Camera x i edge cost) (nextEdge : Nat) :
      Camera x (i+1) nextEdge (cost + (nextEdge - (edge+3)))

theorem Camera.bound (trace : Camera x i edge cost) :
    50 ≤ i ∧ (edge : Int) ≤ x 50 / 256 + 3*((i : Int)-50) + cost := by
  induction trace with
  | start => omega
  | step _ _ ih => omega

/-- For a competitive contact at this wall the release is too early
for the camera to fund a replacement of column 29. -/
theorem releaseLimit (room : FreezeSearch.Room x n count)
    (candidate : FourTwo.Contender x a b) (right : x (a+1) < 469*256) :
    x 50 ≤ 24608 ∧ b ≤ 217 := by
  have opening := Offsets.charge room.opening
  rw [show deficit drop 50 = 17632 by decide,Nat.zero_add] at opening
  have start := room.start
  have endCost := candidate.2.1
  obtain ⟨_,gain,_,duration,_,_,_,_,v,f,recovery,_⟩ := candidate.1
  have paid := (pairedRecovery recovery).2
  unfold lost at *
  omega

theorem Camera.early (trace : Camera x i edge cost)
    (room : FreezeSearch.Room x n count) (candidate : FourTwo.Contender x a b)
    (right : x (a+1) < 469*256) (time : i ≤ b) (extra : cost ≤ 10) : edge < 608 := by
  have := trace.bound
  have := releaseLimit room candidate right
  omega

/-- Replace the absolute camera limit by a history that can end
anywhere up to release. No lower bound on scroll or task progress. -/
def Timed (rom : ROM) (x : Nat → Int) (b : Nat) (s : CPU) (p h : Nat) :=
  s.ram 0x6d = 1 ∧ s.ram 0x86 = BitVec.ofNat 8 (p-256) ∧
  s.ram 0xeb = 14 ∧ s.ram 0xce = BitVec.ofNat 8 h ∧
  (h = 168 → s.ram 0x67d = 0xc2 → ∃ t, secondFoot rom (coinEntry t p) = true) ∧
  ∃ image edge r loss c t i cost, Layout image ∧
    FieldFrom image (Fresh image) edge r loss c t s.ram ∧
    Camera x i edge cost ∧ i ≤ b ∧ cost ≤ 10

theorem timedArc (room : FreezeSearch.Room x n count) (candidate : FourTwo.Contender x a b)
    (arc : ArcUsing (Timed rom x b) rom x a b) : ArcCoverage rom x a b := by
  have right := arc.2.1
  apply arc.project
  rintro s p h _ _ ⟨pg,px,index,height,foot,image,edge,r,loss,c,t,i,cost,
    layout,path,camera,time,extra⟩
  have early := camera.early room candidate right time extra
  exact History.probes layout (path.fresh early) pg px index height foot

#print axioms releaseLimit
#print axioms timedArc

end Speedrun.Warps.Skid.Draw
