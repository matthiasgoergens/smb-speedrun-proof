import Speedrun.ReleaseSide

namespace Speedrun.Warps.Skid
open Selector NES

def LowerState.topFall (u : LowerState) :=
  u.mode ≠ 0 ∧ 117 ≤ u.y ∧ u.y ≤ 127 ∧ u.vy.msb = false

/-- From the top foot band one downward update either remains
in that band or snaps to the top surface at 128. -/
theorem LowerUpdate.topFall (code : PairCode rom) (start : LowerState.topFall u)
    (step : LowerUpdate rom u w air) :
    (w.topFall ∧ step.z = w.y ∧ step.head.msb = false) ∨
      (w.y = 128 ∧ w.mode = 0) := by
  obtain ⟨moving,lo,hi,down⟩ := start
  have move := step.move
  rw [LowerMove,ite_eq_right moving] at move
  obtain ⟨low,frac,vertical,speed,keep⟩ := move
  have sign : ∀ d : Byte, d.msb = false → 0 ≤ signedByte d.toFin := by decide
  have := sign _ down
  obtain ⟨_,cap,fall,_⟩ := vertical.bounds code.gravity (by omega) (by omega) speed
  have floor := fall (by omega)
  by_cases land : step.z%16 < 5
  · rcases step.land land with snap | ⟨_,bad,_⟩
    · obtain ⟨_,height,mode⟩ := snap.result code.snap
      exact .inr ⟨by omega,mode⟩
    exact (moving bad).elim
  obtain ⟨pos,mode,vy⟩ := step.keep (by omega)
  exact .inl ⟨⟨mode,by omega,by omega,vy ▸ keep down⟩,pos.symm,keep down⟩

/-- Carry the exact height into the top side probes. -/
def SideAt (rom : ROM) (x v : Int) (y : Nat) :=
  ∃ (s u : CPU) (p : Nat), coord u.ram / 256 = p ∧
    topSide rom (topSetup s p y) (fun d ↦ d == u.ram 0) = true ∧
    check rom (fun m ↦ decide (coord m = x ∧ (velocity m).units = v)) 36 0xdf4b u = true

theorem SideAt.contact (path : SideAt rom x v y) (lo : 120 ≤ y) (hi : y ≤ 132) :
    TopContact rom x v := by
  obtain ⟨s,u,p,rest⟩ := path
  exact ⟨s,u,p,y,lo,hi,rest⟩

/-- After a landing, the following move may wait or launch. If
still falling, trace the next foot probes or the side call after
snapping to the surface. -/
def TopFollow (rom : ROM) (u : LowerState) (x v : Int) :=
  (u.mode = 0 → ∃ z, (z = u.y ∨ NextAir rom u.y u.mode z) ∧ SideAt rom x v z) ∧
  (u.mode ≠ 0 → ∃ w air, ∃ step : LowerUpdate rom u w air,
    step.probes x v ∧ (w.mode = 0 → SideAt rom x v w.y))

theorem TopFollow.contact (code : PairCode rom) (start : LowerState.topFall u)
    (one : LowerUpdate rom u w air) (next : TopFollow rom w x v) :
    TopContact rom x v ∨ FeetContact rom x v := by
  rcases one.topFall code start with ⟨fall,_,_⟩ | ⟨base,ground⟩
  · obtain ⟨q,_,step,probes,side⟩ := next.2 fall.1
    rcases step.topFall code fall with ⟨⟨_,low,high,_⟩,pos,sign⟩ | ⟨land,mode⟩
    · obtain ⟨t,y,vy,tiles,path⟩ := probes (by omega)
      have band : FootBand step.z := by unfold FootBand; omega
      exact .inr ⟨t,⟨tiles,y.symm ▸ band,.inl (by rw [vy,sign])⟩,path⟩
    exact .inl ((side mode).contact (by omega) (by omega))
  obtain ⟨z,jump,side⟩ := next.1 ground
  left
  rcases jump with same | air
  · exact side.contact (by omega) (by omega)
  rw [ground] at air
  have := air.height code.jump code.gravity (by omega)
  exact side.contact (by omega) (by omega)

/-- Accept either a projected initial state or a trace of the last foot push. -/
def DescentStart (rom : ROM) (x v : Int) (u : LowerState) :=
  (FootBand u.y ∧ u.mode ≠ 0 ∧ u.vy.msb = false ∧ (133 ≤ u.y → 0 ≤ v)) ∨
  (ReleaseCode rom ∧ ReleaseFoot rom x v u)

/-- Share the same recovery evidence across foot and side corrections.
For a side push, the history is only needed on a far release. -/
def WallStart (rom : ROM) (x : Nat → Int) (a b : Nat) (v : Int) (u : LowerState) :=
  DescentStart rom (x b) v u ∨
    (ReleaseSide rom (x b) v u ∧ (479*256 ≤ x b → SideHistory rom x a b u))

/-- Only request evidence for the actual height at release.
For a lower entry, follow ten steps, including waits and relaunches.
For a top entry, the first two suffice. -/
def WallDescent (rom : ROM) (x : Nat → Int) (a b n : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  ∃ (u : Nat → LowerState), ∃ v f air,
    WallStart rom x a b (v 0) (u 0) ∧
    Recovery.Trace x b 21 v f ∧
    ((u 0).y < 128 →
      (x b < 477*256 ∨ TerminalCoverage rom x a b ∨ TopSpan rom x a b (u 0)) ∧
      Nonempty (LowerUpdate rom (u 0) (u 1) (air 0)) ∧
      TopFollow rom (u 1) (x (b+2)) (v 2)) ∧
    (133 ≤ (u 0).y → Calls rom x b v f air 10 ∧
      PairTiming rom x a b n v f ∧ (LowerSteps rom x b v air u ∨ CoinSteps rom x b v air u))

theorem WallDescent.excluded (code : PairCode rom) (side : TopCode rom)
    (floor : BandCode rom) (brick : LowerHeadCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom) (gravity : PlayerGravity rom)
    (clear : TopGeometry rom) (room : FreezeSearch.Room x n count) (short : n ≤ 576) (finish : b+21 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (budget : PipeBudget x a b n) (path : WallDescent rom x a b n) : False := by
  obtain ⟨left,right,u,v,f,air,release,trace,top,lower⟩ := path
  obtain ⟨_,_,_,_,lo,hi,_⟩ := (schedule candidate opening).2.2 left right
  have cases : (u 0).topFall ∨ ((u 0).belowTop ∧ 0 ≤ v 0) := by
    rcases release with foot | ⟨push,history⟩
    · obtain ⟨band,mode,down,initialSpeed⟩ : FootBand (u 0).y ∧ (u 0).mode ≠ 0 ∧
          (u 0).vy.msb = false ∧ (133 ≤ (u 0).y → 0 ≤ v 0) := by
        rcases foot with projected | ⟨checks,path⟩
        · exact projected
        obtain ⟨band,mode,down,start,_⟩ := path.result code checks gate clear (by omega) (by omega)
        exact ⟨band,mode,down,fun _ ↦ start⟩
      unfold FootBand at band
      by_cases high : (u 0).y < 128
      · exact .inl ⟨mode,by omega,by omega,down⟩
      exact .inr ⟨.inr ⟨mode,by omega,by omega,down⟩,initialSpeed (by omega)⟩
    obtain ⟨far,start,_⟩ := push.far code loop column (by omega)
    exact .inr ⟨(history far).lower code brick side clear candidate opening right far
      (by omega),start⟩
  rcases cases with start | ⟨initial,start⟩
  · obtain ⟨mode,low,high,down⟩ := start
    obtain ⟨near,⟨one⟩,next⟩ := top (by omega)
    have pos : x b < 477*256 := by
      rcases near with pos | fall | span
      · exact pos
      · exact fall.bound floor candidate opening right
      exact span.release code brick candidate opening right low (by omega)
    obtain ⟨lo,hi,fast⟩ := secondByTrace candidate left trace pos
    have start : (u 0).topFall := ⟨mode,low,high,down⟩
    rcases next.contact code start one with hit | hit
    · have := hit.slow side code.wall lo hi
      omega
    have := hit.slow code.direction code.foot code.probe code.scroll code.head code.bump
      code.wall lo (by omega)
    omega
  obtain ⟨calls,timing,updates⟩ := lower (by
    rcases initial with ground | falling <;> omega)
  have pair : PairTrace rom x a b n := by
    rcases updates with normal | pickup
    · have passage : LowerPassage rom x b v air := ⟨u,initial,normal⟩
      exact passage.pairTrace code brick left right trace calls start timing
    refine ⟨left,right,v,f,air,trace,calls,start,timing,?_⟩
    intro i lo hi fast first bounds
    have move := firstPairStep code.movement trace calls start lo hi fast first
    exact pickup.observe code brick loop initial lo hi fast bounds move.2
  exact pair.excluded code side brick loop column gate gravity room short finish candidate opening budget

#print axioms WallDescent.excluded
end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.TopFollow.contact
