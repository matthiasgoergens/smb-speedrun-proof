import Speedrun.PairDeadline

namespace Speedrun.Warps.Skid
open Selector NES

/-- Include falls which have never landed. Mario may enter the
lower part of the wall anywhere from Y 133 to Y 175. -/
def LowerState.belowTop (u : LowerState) :=
  (u.mode = 0 ∧ (u.y = 144 ∨ u.y = 160 ∨ u.y = 176)) ∨
    (u.mode ≠ 0 ∧ 133 ≤ u.y ∧ u.y ≤ 175 ∧ u.vy.msb = false)

/-- A downward update cannot skip the landing band. A relaunch
from a lower surface meets the brick above it. -/
theorem LowerUpdate.belowTop (code : PairCode rom) (brick : LowerHeadCode rom)
    (start : LowerState.belowTop u) (step : LowerUpdate rom u w air) :
    w.belowTop ∧ (air = true → u.mode = 0 → 5 ≤ step.z%16) ∧
    (5 ≤ step.z%16 → FootBand step.z ∧ step.head.msb = false) := by
  rcases start with ⟨ground,row⟩ | ⟨moving,lo,hi,down⟩
  · obtain ⟨inside,jump,_,band⟩ := step.preserve code brick row (.inl ⟨rfl,ground⟩)
    refine ⟨?_,jump,band⟩
    rcases inside with ⟨eq,mode⟩ | ⟨lt,reach,mode,sign⟩
    · exact .inl ⟨mode,eq.symm ▸ row⟩
    exact .inr ⟨mode,by omega,by omega,sign⟩
  have move := step.move
  rw [LowerMove,ite_eq_right moving] at move
  obtain ⟨low,frac,vertical,speed,keep⟩ := move
  have sign : ∀ d : Byte, d.msb = false → 0 ≤ signedByte d.toFin := by decide
  have := sign _ down
  obtain ⟨_,cap,fall,_⟩ := vertical.bounds code.gravity (by omega) (by omega) speed
  have floor := fall (by omega)
  refine ⟨?_,fun _ g ↦ (moving g).elim,fun offset ↦ ⟨?_,keep down⟩⟩
  · by_cases land : step.z%16 < 5
    · rcases step.land land with snap | ⟨_,bad,_⟩
      · obtain ⟨_,height,mode⟩ := snap.result code.snap
        exact .inl ⟨mode,by omega⟩
      exact (moving bad).elim
    obtain ⟨pos,mode,vy⟩ := step.keep (by omega)
    exact .inr ⟨mode,by omega,by omega,vy ▸ keep down⟩
  unfold FootBand
  omega

theorem LowerUpdate.belowContact (code : PairCode rom) (brick : LowerHeadCode rom)
    (start : LowerState.belowTop u) (step : LowerUpdate rom u w air)
    (flying : air = true) (probe : step.probes x v) :
    FeetContact rom x v ∨ (u.mode ≠ 0 ∧ w.mode = 0) := by
  obtain ⟨_,jump,band⟩ := step.belowTop code brick start
  by_cases offset : 5 ≤ step.z%16
  · obtain ⟨t,y,vy,tiles,path⟩ := probe offset
    obtain ⟨whereAt,down⟩ := band offset
    exact .inl ⟨t,⟨tiles,y.symm ▸ whereAt,.inl (by rw [vy,down])⟩,path⟩
  rcases step.land (by omega) with snap | ⟨bad,_⟩
  · exact .inr ⟨fun g ↦ offset (jump flying g),(snap.result code.snap).2.2⟩
  simp [flying] at bad

/-- Horizontal observations are needed only on airborne moves with
positive speed in the tested columns. No launch time or row is fixed. -/
def LowerSteps (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int) (air : Nat → Bool)
    (u : Nat → LowerState) :=
    ∀ j < 10, (u j).belowTop →
      ∃ step : LowerUpdate rom (u j) (u (j+1)) (air j),
        air j = true → 256 ≤ v (j+1) → 474*256 ≤ x (b+j+1) → x (b+j+1) < 488*256 →
          step.probes (x (b+j+1)) (v (j+1))

def LowerPassage (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int) (air : Nat → Bool) :=
  ∃ u : Nat → LowerState, (u 0).belowTop ∧
    LowerSteps rom x b v air u

theorem LowerPassage.observe (code : PairCode rom) (brick : LowerHeadCode rom)
    (path : LowerPassage rom x b v air) (lo : 1 ≤ i) (hi : i ≤ 9)
    (pair : AirPair v f air i)
    (bounds : ∀ j ≤ i+1, 474*256 ≤ x (b+j) ∧ x (b+j) < 488*256) :
    PairObservation rom x b v i := by
  obtain ⟨u,start,calls⟩ := path
  have inside (j : Nat) (h : j ≤ 10) : (u j).belowTop := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have prev := ih (by omega)
      obtain ⟨step,_⟩ := calls j h prev
      exact (step.belowTop code brick prev).1
  have contact (j : Nat) (h : j ≤ i) (fly : air j = true) (fast : 256 ≤ v (j+1)) :
      FeetContact rom (x (b+j+1)) (v (j+1)) ∨ ((u j).mode ≠ 0 ∧ (u (j+1)).mode = 0) := by
    have prev := inside j (by omega)
    obtain ⟨step,probe⟩ := calls j (by omega) prev
    have range := bounds (j+1) (by omega)
    rw [← Nat.add_assoc] at range
    exact step.belowContact code brick prev fly (probe fly fast range.1 range.2)
  obtain ⟨one,two,_,_,speed,next⟩ := pair
  have eq : i-1+1 = i := by omega
  have first := contact (i-1) (by omega) one (by rw [eq]; omega)
  rw [Nat.add_assoc,eq] at first
  rcases first with hit | ⟨_,land⟩
  · exact .inl (.inl hit)
  rcases contact i (by omega) two (by omega) with hit | ⟨bad,_⟩
  · exact .inr (.inr (.inl hit))
  exact (bad land).elim

theorem LowerPassage.pairTrace (code : PairCode rom) (brick : LowerHeadCode rom)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (trace : Recovery.Trace x b 21 v f) (calls : Calls rom x b v f air 10)
    (start : 0 ≤ v 0) (timing : PairTiming rom x a b n v f)
    (path : LowerPassage rom x b v air) : PairTrace rom x a b n :=
  ⟨left,right,v,f,air,trace,calls,start,timing,
    fun _ lo hi pair _ bounds ↦ path.observe code brick lo hi pair bounds⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.LowerPassage.observe
