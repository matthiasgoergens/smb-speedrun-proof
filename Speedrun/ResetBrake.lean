import Speedrun.GroundLink
import Speedrun.DriftCount
import Speedrun.RapidWindow

namespace Speedrun.Warps.Skid
open Selector Offsets NES World11.Accel

/-- With no skid reset, an ordinary movement call from speed
byte five through ten cannot gain over 64 and clear its speed.
The backward correction would consume the whole raw move. -/
theorem noSkidEntry (code : MotionCode rom) (wall : ImpedeBlock rom)
    (call : BurstCall rom x y v z face next False (fun f pad ↦ f.base pad = f.velocity))
    (large : x+64 < y) (low : z ≤ 255) (lo : 1280 ≤ v) (hi : v < 2816) :
    PushEntry rom v := by
  obtain ⟨s,reg,f,pad,buttons,raw,w,ready,rfl,rfl,speed,faceEq,input,filtered,spring,
    start,margin,land,table,observed,exit,_,keep⟩ := call
  have bounded := f.base_bounded pad ready
  rw [← speed] at bounded
  have same := speed.trans keep
  refine ⟨s,reg,buttons,pad.air,by rw [same],bounded,filtered,land,?_⟩
  obtain ⟨u,step,_,_,result⟩ :=
    motion_recovery code s reg f pad ready speed faceEq input buttons filtered spring land table
  unfold coord at observed start
  rw [result (fun p u g ↦ decide (g = next ∧ p = raw ∧ u.units = w)),
    decide_eq_true_eq,start] at observed
  obtain ⟨rfl,rfl,rfl⟩ := observed
  rw [result (fun _ u _ ↦ decide (u.units ≤ 255)),decide_eq_true_eq]
  apply Int.le_of_not_gt
  intro high
  have := step.gain
  rcases exit.cases wall (by omega) with ⟨_,same⟩ | ⟨_,⟨slow,_⟩|back⟩ <;> omega

/-- A sustained four-move acceleration can fit the late recovery
deadline on only two release clocks. -/
def BurstClock (x : Nat → Int) (l b : Nat) :=
  l = 201 ∧ ((b = 212 ∧ 122112 ≤ x b ∧ x b ≤ 122159) ∨
    (b = 213 ∧ 122224 ≤ x b ∧ x b ≤ 122415))

/-- On a grounded horizontal update the subsequent probe is
aligned with the floor or still rising. Alternatively trace
the prior background checks and the intervening writes.
Airborne updates have no restriction on height or speed. -/
def SkidProbe (rom : ROM) (x y v z : Int) :=
  StripCode rom ∧ OffsetCode rom ∧ ∃ height vy face next,
    RapidStep rom x y height vy ∧
    BurstCall rom x y v z face next False
      (fun _ pad ↦ pad.air = false → height % 4096 < 1280 ∨ vy < 0 ∨ GroundSnap.Link rom height)

theorem SkidProbe.entry (code : MotionCode rom) (wall : ImpedeBlock rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (gate : FootGate rom)
    (snap : SnapCode rom) (probe : SkidProbe rom x y v z)
    (left : 463*256 ≤ y) (right : y < 479*256)
    (large : x+64 < y) (low : z ≤ 255) (lo : 1280 ≤ v) (hi : v < 2816) :
    PushEntry rom v := by
  obtain ⟨strip,offset,h,vy,face,next,path,call⟩ := probe
  obtain ⟨_,down,band⟩ := path.foot code wall loop column strip gate offset (by omega) left right
  apply noSkidEntry (face := face) (next := next) code wall _ large low lo hi
  obtain ⟨s,reg,f,pad,buttons,raw,w,ready,start,d,speed,faceEq,input,filtered,spring,
    pos,margin,land,table,observed,exit,release,ground⟩ := call
  refine ⟨s,reg,f,pad,buttons,raw,w,ready,start,d,speed,faceEq,input,filtered,spring,
    pos,margin,land,table,observed,exit,release,?_⟩
  have air : pad.air = true := by
    cases eq : pad.air with
    | false =>
      rcases ground eq with aligned | rising | link
      · omega
      · omega
      have := link.aligned snap wall
      omega
    | true => rfl
  simp [Frame.base,Frame.skid,air]

/-- Only a large reset immediately following at least four
positive speed bytes needs the no-skid entry observation. -/
def BrakeAtReset (rom : ROM) (x v : Nat → Int) (l b : Nat) :=
  BurstClock x l b → ∀ i j, l ≤ i → j < b → v i ≤ 255 → LargeReset x v j →
    (∀ t, i < t → t ≤ j → 256 ≤ v t) →
    463*256 ≤ x (j+1) → x (j+1) < 479*256 →
    (j = i+4 ∨ j = i+5) → 1280 ≤ v j → v j ≤ 2415 →
    (lost x b ≤ 14000 → j = i+4 ∧ v j ≤ 1999 ∧ 161 ≤ x (j+1)-x j) →
      PushEntry rom (v j) ∨ SkidProbe rom (x j) (x (j+1)) (v j) (v (j+1)) ∨ ∃ face next,
        BurstCall rom (x j) (x (j+1)) (v j) (v (j+1)) face next False (fun f pad ↦ f.base pad = f.velocity)

theorem BrakeAtReset.quiet (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (gate : FootGate rom)
    (snap : SnapCode rom) (entry : BrakeAtReset rom x v (a+1) b)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255) (stop : v b ≤ 255)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (deadline : lost x b ≤ 14096) : ¬ FastFour x v (a+1) b := by
  have pre := candidate.2.2.1 s opening
  have hit := candidate.1.1
  have time := (shortlist candidate opening).1
  have limit := (schedule candidate opening).2.1
  unfold lost at pre deadline
  unfold slip at limit
  have budget : 256*((b : Int)-a-1)-(x b-x (a+1)) ≤ 911 := by
    by_cases early : a ≤ 199 <;> omega
  have cap (t : Nat) (lo : a+1 ≤ t) (hi : t < b) : x (t+1)-x t ≤ 256 := by
    apply Int.le_of_not_gt
    intro fast
    have := steps.burst start stop (by omega) lo hi (by omega)
    omega
  have travel (i j : Nat) (lo : a+1 ≤ i) (ord : i ≤ j) (hi : j ≤ b) :
      x j-x i ≤ 256*((j : Int)-i) := by
    induction ord with
    | refl => omega
    | @step j h ih =>
      change i ≤ j at h
      have := cap j (by omega) (by omega)
      have := ih (by omega)
      rw [Nat.succ_eq_add_one]
      omega
  rintro ⟨t,lo,hi,fast,positive⟩
  obtain ⟨i,first,before,slow,above⟩ := lastBelow (z := 256)
    (by omega : a+1 ≤ t-3) (by omega : v (a+1) < 256)
  have four := steps.run first (by omega) (by omega : i+4 ≤ b) (by decide) (by
    intro j low high
    by_cases early : j ≤ t-3
    · exact above j low early
    exact positive j (by omega) (by omega))
  rw [show BurstSteps.distance 4 = 304 by decide] at four
  have beforeRun := travel (a+1) i (by omega) first (by omega)
  obtain ⟨r,after,finish,reset,pos⟩ := BurstSteps.firstSlow (by omega : t+1 ≤ b) stop
  have last := positive (t+1) (by omega) (by omega)
  have late : t+1 < r := by
    by_cases eq : t+1 = r
    · rw [eq] at last
      omega
    omega
  let j := r-1
  have eq : j+1 = r := by unfold j; omega
  rw [← eq] at reset
  have afterRun := travel (j+1) b (by omega) (by omega) (by omega)
  have high : x j+64 < x (j+1) := by
    have := travel (i+4) j (by omega) (by omega) (by omega)
    omega
  have rest := travel (i+4) b (by omega) (by omega) (by omega)
  have clock : BurstClock x (a+1) b := by
    unfold BurstClock
    by_cases early : a ≤ 199 <;> by_cases late : 201 ≤ a <;> omega
  have retained (q : Nat) (left : i < q) (right : q ≤ j) : 256 ≤ v q := by
    by_cases early : q ≤ t-3
    · exact above q left early
    by_cases prior : q ≤ t+1
    · exact positive q (by omega) prior
    exact pos q (by omega) (by omega)
  have length : j = i+4 ∨ j = i+5 := by
    by_cases long : i+6 ≤ j
    · have six := steps.run first (by omega) (by omega : i+6 ≤ b) (by decide)
        (fun q a b ↦ retained q a (by omega))
      rw [show BurstSteps.distance 6 = 624 by decide] at six
      have := travel (i+6) b (by omega) (by omega) (by omega)
      omega
    omega
  have speedBound := (steps.speed first (by omega) (by omega : i+(j-i) ≤ b) (by omega)).1
  rw [show i+(j-i) = j by omega] at speedBound
  unfold BurstSteps.ceiling at speedBound
  have pipe (cost : lost x b ≤ 14000) : j = i+4 ∧ v j ≤ 1999 ∧ 161 ≤ x (j+1)-x j := by
    unfold lost at cost
    have tight : 256*((b : Int)-a-1)-(x b-x (a+1)) ≤ 815 := by
      unfold BurstClock at clock
      omega
    by_cases five : j = i+5
    · have run := steps.run first (by omega) (by omega : i+5 ≤ b) (by decide)
        (fun q a b ↦ retained q a (by omega))
      rw [show BurstSteps.distance 5 = 448 by decide] at run
      have := travel (i+5) b (by omega) (by omega) (by omega)
      omega
    have same : j = i+4 := by omega
    rw [← same] at four
    omega
  have low : v j < 1280 := by
    apply Int.lt_of_not_ge
    intro speed
    have left : 463*256 ≤ x (j+1) := by unfold BurstClock at clock; omega
    have right : x (j+1) < 479*256 := by
      have := travel (i+4) (j+1) (by omega) (by omega) (by omega)
      unfold BurstClock at clock
      omega
    have proof := entry clock i j first (by omega) (by omega) ⟨reset,high⟩ retained
      left right length speed (by omega) pipe
    have push : PushEntry rom (v j) := by
      rcases proof with direct | probe | ⟨_,_,call⟩
      · exact direct
      · exact probe.entry motion wall loop column gate snap left right high reset speed (by omega)
      exact noSkidEntry motion wall call high reset speed (by omega)
    have := push.slow motion
    omega
  have prev := (steps (j-1) (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at prev
  obtain ⟨_,_,_,move,_⟩ := prev
  have small := move (pos j (by omega) (by omega))
  have smallBound : x j - x (j-1) ≤ 64 := by omega
  have separate : t+1 < j := by
    by_cases same : t+1 = j
    · rw [← same,show t+1-1 = t by omega] at smallBound
      omega
    omega
  have := travel (i+4) (j-1) (by omega) (by omega) (by omega)
  have := cap j (by omega) (by omega)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BrakeAtReset.quiet
