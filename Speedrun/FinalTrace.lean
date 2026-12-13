import Speedrun.FinalPair

namespace Speedrun.Warps.WorldStore
open Skid

/-- An ordinary call with its output linked to the drift speed at
the same tick. No restriction on the incoming speed of that call. -/
def LinkedMove (rom : Selector.ROM) (x : Nat → Int) (a b i : Nat) :=
  ∃ v f k u face next air, v (a+1) ≤ (255 : Int) ∧ BurstSteps x v f (a+1) b ∧
    Call rom k (x i) (x (i+1)) u (v (i+1)) face next air

theorem LastPair.noOrdinary (window : FinalWindow x n a b)
    (right : x (a+1) < 469*256) (code : DriftCode rom)
    (pair : LastPair x b i j) (move : LinkedMove rom x a b i) : False := by
  obtain ⟨v,f,k,u,face,next,air,slow,steps,call⟩ := move
  obtain ⟨⟨lo,gap,hi,_⟩,_,_,cost,time,cap,_⟩ := pair.gate window right
  obtain ⟨_,_,_,_,_,large,_⟩ := pair
  have travel := (call.bounds code.pair.movement).2.1
  rcases large with gain | ⟨rfl,gain⟩
  · have := slowAfterGain steps slow cost time cap lo (by omega) gain
    omega
  have eq := window.2.2.1
  subst a
  change v 201 ≤ 255 at slow
  obtain ⟨w,step,out,_,_⟩ := steps 201 (by decide) (by omega)
  have := step.gain
  omega

/-- Conditions to check after a landing. Either follow the restart
to the selected later advance, or check the landing side collision
and the immediate reply, allowing a subsequent head bump. -/
def AfterStop (rom : Selector.ROM) (x : Nat → Int) (a b i j : Nat) :=
  RestartEnd rom x a b j (j-i-1) ∨ WideLanding rom x a b

/-- No further descent observations are requested after the first
positive-speed probe in the five-pixel landing window. -/
def StillFalling (y v : Nat → Int) (k : Nat) :=
  ∀ r, 1 ≤ r → r < k → 0 < v r → 1280 ≤ y r%4096

def LastTrace (rom : Selector.ROM) (x : Nat → Int) (a b i j : Nat) :=
  LinkedMove rom x a b i ∨ ForwardSide rom (x (i+1)) ∨
  ∃ (y v : Nat → Int) (g : Nat),
    SpanEntry rom (x i) (x (i+1)) (y 0) (v 0) ∧ ProbeLaunch rom x a i (v 0) g ∧
    (g = 144 → ∀ k < 7, StillFalling y v k → 0 ≤ v k → v k ≤ 1295+144*(k:Int) →
      1280 ≤ y k%4096 → y k < 207*256 ∧ ∃ f, 96 ≤ f ∧ f ≤ 144 ∧ (k < 4 → f = g) ∧
        ToFeet.Step rom (y k) (v k) (y (k+1)) (v (k+1)) f) ∧
    (g = 144 → ∀ k, 1 ≤ k → k ≤ 7 → StillFalling y v k → 0 < v k → y k%4096 < 1280 →
      OffsetPass rom (y k) ∨
        (117*256 ≤ y k ∧ y k < 176*256 ∧ ∃ out, LandingTrace rom (x (i+k+1)) (y k) out ∧
          (out = 0 → AfterStop rom x a b i j)))

theorem AfterStop.excluded (code : DriftCode rom) (window : FinalWindow x n a b)
    (right : x (a+1) < 469*256) (gate : FinalGate x a b i j)
    (stop : AfterStop rom x a b i j) : False := by
  rcases stop with restart | landing
  · exact restart.finalExcluded code gate
  have := window.2.2.2.1
  obtain ⟨_,_,_,cost,_,cap,_⟩ := gate
  exact landing.capped code (by omega) right cost cap

theorem LastTrace.excluded (code : DriftCode rom) (window : FinalWindow x n a b)
    (right : x (a+1) < 469*256) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (pair : LastPair x b i j) (path : LastTrace rom x a b i j) : False := by
  have gate := pair.gate window right
  obtain ⟨lo,gap,hi,_,_,left,edge,inside⟩ := gate.1
  rcases path with move | side | ⟨y,v,g,entry,jump,calls,floor⟩
  · exact pair.noOrdinary window right code move
  · exact side.excluded code left edge
  have clear (rate : g = 144) (k : Nat) (time : k ≤ 8) : StillFalling y v k := by
    induction k with
    | zero => intro r h lt; omega
    | succ k ih =>
      have prior := ih (by omega)
      intro r l h down
      by_cases early : r < k
      · exact prior r l early down
      have eq : r = k := by omega
      subst r
      apply Int.le_of_not_gt
      intro low
      rcases floor rate k l (by omega) prior down low with pass | ⟨top,bottom,out,obs,reply⟩
      · exact (Int.not_lt.mpr (pass.band code.offset)) low
      obtain ⟨a1,a2⟩ := inside (i+k) (by omega) (by omega)
      exact (reply (obs.stop code.floor a1 a2 top bottom low)).excluded code window right gate
  have flight : SpanFlight rom x a i :=
    ⟨y,v,g,entry,jump,fun rate k h ↦ calls rate k h (clear rate k (by omega)),
      fun rate k l h down low ↦ False.elim
        ((Int.not_lt.mpr (clear rate 8 (by decide) k l (by omega) down)) low)⟩
  exact Spanned.excluded code start opening candidate ⟨i,j,gate.1,flight⟩

/-- Given at least one qualifying pair, check a single such pair.
A restart or landing may also be explained directly. -/
def LastCheck (rom : Selector.ROM) (x : Nat → Int) (a b : Nat) :=
  (∃ i j, LastPair x b i j) → ∃ i j, LastPair x b i j ∧
    (LastTrace rom x a b i j ∨ AfterStop rom x a b i j ∨ SpanFlight rom x a i)

theorem LastCheck.excluded (code : DriftCode rom) (window : FinalWindow x n a b)
    (right : x (a+1) < 469*256) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (check : LastCheck rom x a b) : False := by
  obtain ⟨i,j,pair,obs | stop | flight⟩ := check (window.pair right)
  · exact obs.excluded code window right start opening candidate pair
  · exact stop.excluded code window right (pair.gate window right)
  exact Spanned.excluded code start opening candidate ⟨i,j,(pair.gate window right).1,flight⟩

#print axioms LastCheck.excluded
end Speedrun.Warps.WorldStore
