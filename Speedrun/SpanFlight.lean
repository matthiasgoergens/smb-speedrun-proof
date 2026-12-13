import Speedrun.RecordedBump
import Speedrun.EightPassage
import Speedrun.EntryCrossing

namespace Speedrun.Warps.WorldStore
open Skid Selector

structure DriftCode (rom : Selector.ROM) : Prop extends ContactCode rom where
  air : Air.Code rom
  strip : StripCode rom
  offset : OffsetCode rom
  passage : PassageCode rom
  entryFeet : FeetAt rom 469

/-- Two advances separated by at least seven moves. All probes after
the first fall inside the landing routine's horizontal range. -/
def GateSpan (x : Nat → Int) (a b i j : Nat) :=
  a+1 ≤ i ∧ i+7 ≤ j ∧ j < b ∧
    (33 ≤ x (i+1)-x i ∨ (0 < x (i+1)-x i ∧ x (i+1)/256 = 469)) ∧
    0 < x (j+1)-x j ∧ 463*256 ≤ x (i+1) ∧ x (i+1) < 479*256 ∧
    ∀ t, i < t → t ≤ j → 469*256 ≤ x (t+1) ∧ x (t+1) < 483*256

def ForwardSide (rom : ROM) (stop : Int) :=
  ∃ raw s h, raw < stop ∧ 72 ≤ h ∧ h < 184 ∧
    SidePass rom raw stop (sideColumn s (raw/256).toNat h)

theorem ForwardSide.excluded (code : DriftCode rom)
    (left : 463*256 ≤ stop) (right : stop < 479*256)
    (side : ForwardSide rom stop) : False := by
  obtain ⟨raw,s,h,advance,lo,hi,path⟩ := side
  obtain ⟨pos,fail⟩ := path.left code.pair.wall code.loop advance
  by_cases early : (raw/256).toNat < 474
  · rw [code.column s _ h (by omega) early lo hi] at fail
    contradiction
  rw [code.strip s _ h (by omega) (by omega) lo hi] at fail
  contradiction

/-- For a small advance entering pixel 469 the ordinary branch
includes the foot contact. For larger gains a speed cap suffices. -/
def SpanEntry (rom : ROM) (start stop y v : Int) :=
  (33 ≤ stop-start ∧ RapidStep rom start stop y v) ∨
  (stop/256 = 469 ∧ OrdinaryEntry rom start stop) ∨
  ForwardSide rom stop ∨
  (FootPass rom v ∧ OffsetPass rom y)

theorem SpanEntry.band (code : DriftCode rom)
    (path : SpanEntry rom start stop y v) (gain : 0 < stop-start)
    (left : 463*256 ≤ stop) (right : stop < 479*256) :
    0 ≤ v ∧ 1280 ≤ y%4096 := by
  rcases path with ⟨fast,step⟩ | ⟨pixel,ordinary⟩ | side | ⟨foot,offset⟩
  · exact (step.foot code.pair.movement code.pair.wall code.loop code.column code.strip
      code.gate code.offset fast left right).2
  · have := ordinary.stopped code.pair code.entryFeet pixel
    omega
  · exact False.elim (side.excluded code left right)
  exact ⟨foot.down code.gate,offset.band code.offset⟩

/-- Between separated advances, follow one uninterrupted descent.
Only a probe inside the five-pixel landing window without a
foot correction needs a floor trace. Its speed must survive the landing routine for this flight
to continue. The final three updates can vary their dry gravity. -/
def SpanFlight (rom : ROM) (x : Nat → Int) (a i : Nat) :=
  ∃ (y v : Nat → Int) (g : Nat),
    SpanEntry rom (x i) (x (i+1)) (y 0) (v 0) ∧ ProbeLaunch rom x a i (v 0) g ∧
    (g = 144 → ∀ k < 7, 0 ≤ v k → v k ≤ 1295+144*(k:Int) → 1280 ≤ y k%4096 →
      y k < 207*256 ∧ ∃ f, 96 ≤ f ∧ f ≤ 144 ∧ (k < 4 → f = g) ∧
        ToFeet.Step rom (y k) (v k) (y (k+1)) (v (k+1)) f) ∧
    (g = 144 → ∀ k, 1 ≤ k → k ≤ 7 → 0 < v k → y k%4096 < 1280 →
      OffsetPass rom (y k) ∨ 117*256 ≤ y k ∧ y k < 176*256 ∧ LandingTrace rom (x (i+k+1)) (y k) (v k))

theorem SpanFlight.excluded (code : DriftCode rom)
    (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x a b) (lo : a+1 ≤ i) (early : i+8 ≤ b)
    (gain : 0 < x (i+1)-x i) (left : 463*256 ≤ x (i+1)) (right : x (i+1) < 479*256)
    (inside : ∀ t, i < t → t ≤ i+7 → 469*256 ≤ x (t+1) ∧ x (t+1) < 483*256)
    (flight : SpanFlight rom x a i) : False := by
  obtain ⟨y,v,g,entry,jump,calls,floor⟩ := flight
  obtain ⟨down,band⟩ := entry.band code gain left right
  obtain ⟨rfl,small⟩ := jump.forced code.toContactCode start opening candidate lo early down
  have update (k : Nat) (h : k < 7) (d : 0 ≤ v k) (cap : v k ≤ 1295+144*(k:Int))
      (openRow : 1280 ≤ y k%4096) :
      y (k+1) = y k + v k ∧ FallUpdate (v k) (v (k+1)) ∧
      (k < 4 → min 1024 (v k + 144) ≤ v (k+1)) := by
    obtain ⟨height,f,low,high,fast,step⟩ := calls rfl k h d cap openRow
    have move := step.integrate code.passage.transit code.air code.pair.movement code.gravity d
      (by omega)
    obtain ⟨pos,speed⟩ := move.descendAtFoot code.gravity height d (by omega)
    exact ⟨pos,by unfold FallUpdate; omega,by omega⟩
  have stay (k : Nat) (h : k ≤ 7) :
      0 ≤ v k ∧ v k ≤ 1295+144*(k:Int) ∧ 1280 ≤ y k%4096 := by
    induction k with
    | zero => exact ⟨down,by simpa using small,band⟩
    | succ k ih =>
      obtain ⟨d,cap,openRow⟩ := ih (by omega)
      have speed := (update k h d cap openRow).2.1
      unfold FallUpdate at speed
      refine ⟨by omega,by omega,Int.le_of_not_gt ?_⟩
      intro window
      rcases floor rfl (k+1) (by omega) h (by omega) window with pass | ⟨low,high,obs⟩
      · exact (Int.not_lt.mpr (pass.band code.offset)) window
      obtain ⟨l,r⟩ := inside (i+(k+1)) (by omega) (by omega)
      have := obs.stop code.floor l r low high window
      omega
  apply eightOffsets (y := y) (v := v) _ (fun _ ↦ by omega)
  · intro k h _
    obtain ⟨d,cap,openRow⟩ := stay k (by omega)
    exact update k h d cap openRow
  · intro k h
    obtain ⟨d,_,openRow⟩ := stay k (by omega)
    exact ⟨d,openRow⟩

def Spanned (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ i j, GateSpan x a b i j ∧ SpanFlight rom x a i

theorem Spanned.excluded (code : DriftCode rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (path : Spanned rom x a b) : False := by
  obtain ⟨i,j,⟨lo,gap,hi,gain,_,l,h,inside⟩,flight⟩ := path
  exact flight.excluded code start opening candidate lo (by omega) (by omega) l h
    (fun t low high ↦ inside t low (by omega))

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.SpanFlight.excluded
