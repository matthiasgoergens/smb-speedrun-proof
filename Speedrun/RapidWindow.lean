import Speedrun.PageGate
import Speedrun.ToFeet
import Speedrun.AirFeed
import Speedrun.FootEntry
import Speedrun.WallTravel
import Speedrun.VaryingProbes
import Speedrun.SecondFoot
import Speedrun.RapidGate

namespace Speedrun.Warps.Skid
open Selector

def RapidChoice (rom : ROM) (start stop : Int) (foot : Prop) :=
  (∃ i u w face next air, u ≤ 255 ∧ Call rom i start stop u w face next air) ∨
  (∃ raw s h, raw < stop ∧ 72 ≤ h ∧ h < 184 ∧
    SidePass rom raw stop (sideColumn s (raw/256).toNat h)) ∨
  foot

theorem RapidChoice.required (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (strip : StripCode rom)
    (path : RapidChoice rom start stop foot) (gain : 33 ≤ stop-start)
    (low : 463*256 ≤ stop) (high : stop < 479*256) : foot := by
  rcases path with ⟨_,_,_,_,_,_,slow,call⟩ | ⟨raw,s,h,advance,lo,hi,side⟩ | hit
  · obtain ⟨step,move,_⟩ := call.bounds motion
    have := step.gain
    omega
  · obtain ⟨eq,fail⟩ := side.left wall loop advance
    by_cases early : (raw/256).toNat < 474
    · rw [column s _ h (by omega) early lo hi] at fail
      contradiction
    rw [strip s _ h (by omega) (by omega) lo hi] at fail
    contradiction
  exact hit

/-- Ordinary motion after a cleared speed byte, a forward side
correction, or the two branch observations for a foot correction.
The side height may differ from the foot height after a landing. -/
def RapidStep (rom : ROM) (start stop y v : Int) :=
  RapidChoice rom start stop (y < 207*256 ∧ FootPass rom v ∧ OffsetPass rom y)

theorem RapidStep.foot (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (strip : StripCode rom)
    (gate : FootGate rom) (offset : OffsetCode rom)
    (path : RapidStep rom start stop y v) (gain : 33 ≤ stop-start)
    (low : 463*256 ≤ stop) (high : stop < 479*256) :
    y < 207*256 ∧ 0 ≤ v ∧ 1280 ≤ y%4096 := by
  obtain ⟨bound,foot,pass⟩ := RapidChoice.required motion wall loop column strip path gain low high
  exact ⟨bound,foot.down gate,pass.band offset⟩

/-- Only ten adjacent probe states matter. Supply the local
gravity link on successive advances. The incoming jump, including
its origin, class, button sequence and age, is unrestricted. -/
def RapidWindow (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ y v : Nat → Int,
    (∀ k < 10, let i := a+1+k
      i < b → 33 ≤ x (i+1)-x i → RapidStep rom (x i) (x (i+1)) (y k) (v k)) ∧
    (∀ k < 9, let i := a+1+k
      i+1 < b → 33 ≤ x (i+1)-x i → 33 ≤ x (i+2)-x (i+1) →
      0 ≤ v k → 1280 ≤ y k%4096 →
      (v k ≤ 1407 ∨ 1536 ≤ v k ∧ v k ≤ 1551) ∧ ∃ g,
        ((96 ≤ g ∧ g ≤ 144) ∨ (JumpTree rom ∧ ForceCode rom ∧ SelectedFall rom (v k) g)) ∧
        Integrate rom (y k) (v k) (y (k+1)) (v (k+1)) g)

theorem RapidWindow.blocked (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (strip : StripCode rom)
    (gate : FootGate rom) (offset : OffsetCode rom) (gravity : PlayerGravity rom)
    (path : RapidWindow rom x a b) (time : a+11 ≤ b)
    (gain : ∀ i, a+1 ≤ i → i < b → 33 ≤ x (i+1)-x i)
    (pixels : ∀ k < 10, 463*256 ≤ x (a+1+k+1) ∧ x (a+1+k+1) < 479*256) : False := by
  obtain ⟨y,v,path,calls⟩ := path
  have band (k : Nat) (h : k < 10) : y k < 207*256 ∧ 0 ≤ v k ∧ 1280 ≤ y k%4096 := by
    have adv := gain (a+1+k) (by omega) (by omega)
    exact (path k h (by omega) adv).foot motion wall loop column strip gate offset adv
      (pixels k h).1 (pixels k h).2
  apply tenProbes (y := y) (v := v) (fun k h ↦ (band k (by omega)).2.2)
  intro k h
  obtain ⟨hi,down,inside⟩ := band k (by omega)
  obtain ⟨cap,g,source,step⟩ := calls k h (by omega)
    (gain _ (by omega) (by omega)) (gain (a+1+k+1) (by omega) (by omega)) down inside
  have rate : 96 ≤ g ∧ g ≤ 144 := by
    rcases source with bounds | ⟨tree,force,sel⟩
    · exact bounds
    exact sel.rate tree force down
  obtain ⟨pos,speed⟩ := step.descendAtFoot gravity hi down (by omega)
  exact ⟨down,cap,pos,by omega,by omega,by omega⟩

/-- For a fixed rate it suffices to check the speed at the first
probe. Rates above 128 can overshoot for one extra update. -/
def FallRange (v : Int) (g : Nat) :=
  v ≤ 1407 ∨ 128 < g ∧ 1536 ≤ v ∧ v ≤ 1551

theorem FallRange.next (gravity : PlayerGravity rom) (range : FallRange v g)
    (step : Integrate rom y v z w g) (hi : y < 207*256)
    (down : 0 ≤ v) (rate : 96 ≤ g ∧ g ≤ 144) : FallRange w g := by
  have := (step.descendAtFoot gravity hi down (by unfold FallRange at range; omega)).2
  unfold FallRange at *
  omega

/-- Trace only velocity and the fall byte from a dry jump.
Height may change arbitrarily between calls. -/
inductive DryHistory (rom : ROM) : Int → Nat → Prop where
  | jump (s : CPU) (dry : s.ram 0x704 = 0) (free : s.ram 0x1d ≠ 3)
      (pressed : launch s.ram = true)
      (entry : run rom (.before 0xb51c) (fun m ↦ decide
        (verticalSpeed m = v ∧ (m 0x70a).toNat = g)) 80 0xb450 s = true) :
      DryHistory rom v g
  | update : DryHistory rom v g → Integrate rom y v z w f →
      (0 ≤ v → f = g) → DryHistory rom w g

theorem DryHistory.air (code : Air.Code rom) (move : MotionCode rom)
    (history : DryHistory rom v g) (step : Air.Step rom y v z w g) :
    DryHistory rom w g := by
  obtain ⟨_,call,fixed⟩ := step.gravity code move
  exact history.update call fixed

#print axioms DryHistory.air

/-- A dry launch cannot enter the second overshoot interval.
Only rates above 128 can skip from below 1152 to at least 1280.
At that rate the following addition forces a clamp. -/
theorem DryHistory.tight (tree : JumpTree rom) (gravity : PlayerGravity rom)
    (history : DryHistory rom v g) : -1280 ≤ v ∧ (v ≤ 1151 ∨ 128 < g ∧ 1280 ≤ v ∧ v ≤ 1295) ∧
      96 ≤ g ∧ g ≤ 144 := by
  induction history with
  | @jump v g s dry free pressed entry =>
    let test : LaunchTest := fun _ u f _ later ↦ decide
      (256*NES.signedByte u.toFin + (f.toNat : Int) = v ∧ later.toNat = g)
    have got := launch_model tree s dry free pressed test
    change run rom (.before 0xb51c) (Selector.vertical test) 80 0xb450 s = true at entry
    rw [got] at entry
    cases h : launchClass (s.ram 0x700) <;> rw [h] at entry <;>
      simp only [initBytes,test,decide_eq_true_eq] at entry <;>
      obtain ⟨rfl,rfl⟩ := entry <;> decide
  | @update v g y z w f _ step fixed ih =>
    obtain ⟨p,q,low,high,rebased⟩ := step.rebase gravity
    obtain ⟨lo,range,rate⟩ := ih
    by_cases down : 0 ≤ v
    · have eq := fixed down
      subst f
      have := (rebased.descendAtFoot gravity high down (by omega)).2
      exact ⟨by omega,by omega,rate⟩
    have := (rebased.rise gravity low lo (by omega)).2
    obtain ⟨s,_,_,bound,_⟩ := step
    exact ⟨by omega,.inl (by omega),rate⟩

#print axioms DryHistory.tight

theorem DryHistory.bounds (tree : JumpTree rom) (gravity : PlayerGravity rom)
    (history : DryHistory rom v g) : -1280 ≤ v ∧ FallRange v g ∧ 96 ≤ g ∧ g ≤ 144 := by
  obtain ⟨lo,cap,rate⟩ := history.tight tree gravity
  exact ⟨lo,.inl (by omega),rate⟩

#print axioms DryHistory.bounds

def SeriesStart (rom : ROM) (v : Int) (g : Nat) :=
  (FallRange v g ∧ ((96 ≤ g ∧ g ≤ 144) ∨ (JumpTree rom ∧ ForceCode rom ∧ SelectedFall rom v g))) ∨
  (JumpTree rom ∧ ∃ f, DryHistory rom v f ∧ (f = g ∨ (96 ≤ g ∧ g ≤ 144)))

theorem SeriesStart.bounds (gravity : PlayerGravity rom) (start : SeriesStart rom v g)
    (down : 0 ≤ v) : FallRange v g ∧ 96 ≤ g ∧ g ≤ 144 := by
  rcases start with ⟨range,rate | ⟨tree,force,sel⟩⟩ | ⟨tree,f,history,link⟩
  · exact ⟨range,rate⟩
  · exact ⟨range,sel.rate tree force down⟩
  obtain ⟨_,cap,rate⟩ := history.tight tree gravity
  exact ⟨.inl (by omega),by omega⟩

def SeriesRates (rom : ROM) (v : Int) (g : Nat → Nat) :=
  SeriesStart rom v (g 0) ∧ ∀ k, 0 < k → k < 9 → 96 ≤ g k ∧ g k ≤ 144

/-- Propagate only a loose speed bound until the end of the window.
The exact clamp selects the matching branch in the height search. -/
theorem Heights.ofCalls (gravity : PlayerGravity rom) {y v : Nat → Int} {g : Nat → Nat}
    (band : ∀ k < 10, y k < 207*256 ∧ 0 ≤ v k ∧ 1280 ≤ y k%4096)
    (cap : v 0 ≤ 4095) (rates : ∀ k < 9, Heights.Rate (g k))
    (calls : ∀ k < 9, 0 ≤ v k → 1280 ≤ y k%4096 → v k < 8192 →
      Integrate rom (y k) (v k) (y (k+1)) (v (k+1)) (g k)) :
    y 0 ≤ 35348 := by
  have exactStep (k : Nat) (h : k < 9) (limit : v k < 8192) := by
    obtain ⟨high,down,inside⟩ := band k (by omega)
    exact (calls k h down inside limit).descendExact gravity high down limit
  have bound (k : Nat) (h : k ≤ 9) : v k ≤ 4095 + 144*(k : Int) := by
    induction k with
    | zero => simpa using cap
    | succ k ih =>
      have := ih (by omega)
      have update := (exactStep k h (by omega)).2
      have rate := rates k h
      unfold Heights.Rate at rate
      split at update <;> omega
  apply Heights.upper (v := v) (g := g)
    (fun k h ↦ ⟨(band k (by omega)).1,(band k (by omega)).2.2⟩)
    (fun k h ↦ (band k (by omega)).2.1) cap
  intro k h
  have down := (band k (by omega)).2.1
  obtain ⟨add,update⟩ := exactStep k h (by have := bound k (by omega); omega)
  refine ⟨rates k h,add,?_⟩
  unfold Heights.clamp
  split at update <;> split <;> omega

#print axioms Heights.ofCalls


/-- Either control the initial speed by launch history or use
the height bound. Page evidence at very high speeds removes
the initial speed cap from the latter alternative. -/
def SeriesEntry (rom : ROM) (y v : Nat → Int) (g : Nat → Nat) :=
  SeriesRates rom (v 0) g ∨
    (35348 < y 0 ∧ (v 0 ≤ 4095 ∨ PageGate.Extra rom y v g) ∧ ∀ k < 9, Heights.Rate (g k) ∨
      (JumpTree rom ∧ ForceCode rom ∧ SelectedFall rom (v k) (g k)))

def RapidSeries (rom : ROM) (x : Nat → Int) (a : Nat) :=
  ∃ y v : Nat → Int, ∃ g, SeriesEntry rom y v g ∧
    (∀ k < 10, RapidStep rom (x (a+1+k)) (x (a+1+k+1)) (y k) (v k)) ∧
    (∀ k < 9, 0 ≤ v k → 1280 ≤ y k%4096 → v k < 8192 →
      Integrate rom (y k) (v k) (y (k+1)) (v (k+1)) (g k))

theorem RapidSeries.blocked (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (strip : StripCode rom)
    (gate : FootGate rom) (offset : OffsetCode rom) (gravity : PlayerGravity rom)
    (path : RapidSeries rom x a) (time : a+11 ≤ b)
    (gain : ∀ i, a+1 ≤ i → i < b → 33 ≤ x (i+1)-x i)
    (pixels : ∀ k < 10, 463*256 ≤ x (a+1+k+1) ∧ x (a+1+k+1) < 479*256) :
    False := by
  obtain ⟨y,v,g,source,path,calls⟩ := path
  have band (k : Nat) (h : k < 10) : y k < 207*256 ∧ 0 ≤ v k ∧ 1280 ≤ y k%4096 :=
    (path k h).foot motion wall loop column strip gate offset
      (gain (a+1+k) (by omega) (by omega)) (pixels k h).1 (pixels k h).2
  rcases source with source | ⟨low,cap,rates⟩
  case inr =>
    have dryRates (k : Nat) (h : k < 9) : Heights.Rate (g k) := by
      rcases rates k h with dry | ⟨tree,force,sel⟩
      · exact dry
      exact sel.dryRate tree force (band k (by omega)).2.1
    apply Int.not_le.mpr low
    rcases cap with small | extra
    · exact Heights.ofCalls gravity band small dryRates calls
    exact PageGate.upper gravity band dryRates calls extra
  obtain ⟨init,rate⟩ := source.1.bounds gravity (band 0 (by decide)).2.1
  unfold FallRange at init
  have move (k : Nat) (h : k < 9) (cap : v k ≤ 1807) := by
    obtain ⟨hi,down,inside⟩ := band k (by omega)
    exact (calls k h down inside (by omega)).descendAtFoot gravity hi down (by omega)
  apply varyingProbes (y := y) (v := v) (fun k h ↦ (band k (by omega)).2.2)
    (fun k h ↦ (band k (by omega)).2.1) (by omega)
  · intro high
    have := (move 0 (by decide) (by omega)).2
    simp only [Nat.reduceAdd] at this
    omega
  intro k h cap
  obtain ⟨pos,step⟩ := move k h cap
  have bounds : 96 ≤ g k ∧ g k ≤ 144 := by
    cases k with
    | zero => exact rate
    | succ k => exact source.2 _ (by omega) h
  exact ⟨pos,by unfold FallUpdate; omega⟩

#print axioms RapidSeries.blocked

/-- Vertical inputs are taken at foot entry, outputs at wall
return. Ordinary and side alternatives need no vertical evidence. -/
def LinkedStep (rom : ROM) (start stop y v z w : Int) :=
  RapidChoice rom start stop (FootRoute.Passage rom y v z w)

def ContactSeries (rom : ROM) (x : Nat → Int) (a : Nat)
    (step : Int → Int → Int → Int → Nat → Prop) :=
  ∃ y v z w : Nat → Int, ∃ g, SeriesEntry rom y v g ∧
    (∀ k < 10, LinkedStep rom (x (a+1+k)) (x (a+1+k+1)) (y k) (v k) (z k) (w k)) ∧
    (∀ k < 9, step (z k) (w k) (y (k+1)) (v (k+1)) (g k))

def FootSeries (rom : ROM) (x : Nat → Int) (a : Nat) :=
  ContactSeries rom x a (fun y v z w g ↦ 0 ≤ v → v < 8192 → Integrate rom y v z w g)

theorem airContacts (code : Air.Code rom) (move : MotionCode rom)
    (path : ContactSeries rom x a (Air.Step rom)) : FootSeries rom x a := by
  obtain ⟨y,v,z,w,g,source,paths,calls⟩ := path
  exact ⟨y,v,z,w,g,source,paths,fun k h down _ ↦ (calls k h).integrate code move down⟩

#print axioms airContacts

/-- Run airborne movement and then the post-movement code until
the next probe. Only the vertical bytes cross the return boundary. -/
def ToFeet.Step (rom : ROM) (y v z w : Int) (g : Nat) :=
  ∃ m n, Air.Step rom y v (packedY m) (verticalSpeed m) g ∧
    ToFeet.Path rom 0xb12e m n ∧ packedY n = z ∧ verticalSpeed n = w

theorem ToFeet.Step.integrate (code : ToFeet.Code rom) (air : Air.Code rom)
    (motion : MotionCode rom) (gravity : PlayerGravity rom)
    (step : ToFeet.Step rom y v z w g) (down : 0 ≤ v) (range : v < 8192) :
    Integrate rom y v z w g := by
  obtain ⟨m,n,call,path,rfl,rfl⟩ := step
  have update := call.integrate air motion down
  obtain ⟨_,_,_,hi,rebased⟩ := update.rebase gravity
  have speed := (rebased.descendAtFoot gravity hi down range).2
  have kept := path.preserve code (by omega)
  obtain ⟨pos,pair⟩ := Prod.mk.inj kept
  have vel := (Prod.mk.inj pair).1
  rwa [← pos,← vel]

theorem transitContacts (code : ToFeet.Code rom) (air : Air.Code rom)
    (motion : MotionCode rom) (gravity : PlayerGravity rom)
    (path : ContactSeries rom x a (ToFeet.Step rom)) : FootSeries rom x a := by
  obtain ⟨y,v,z,w,g,source,paths,calls⟩ := path
  exact ⟨y,v,z,w,g,source,paths,fun k h ↦ (calls k h).integrate code air motion gravity⟩

#print axioms transitContacts

def LinkedSeries (rom : ROM) (x : Nat → Int) (a : Nat) :=
  FootRoute.EntryCode rom ∧ FootRoute.Code rom ∧ FootRoute.Suffix rom ∧ FootSeries rom x a

theorem LinkedSeries.project (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (strip : StripCode rom)
    (path : LinkedSeries rom x a)
    (gain : ∀ k < 10, 33 ≤ x (a+1+k+1)-x (a+1+k))
    (pixels : ∀ k < 10, 463*256 ≤ x (a+1+k+1) ∧ x (a+1+k+1) < 479*256) :
    RapidSeries rom x a := by
  obtain ⟨entry,code,suffix,y,v,z,w,g,source,paths,calls⟩ := path
  have fixed (k : Nat) (h : k < 10) :
      RapidStep rom (x (a+1+k)) (x (a+1+k+1)) (y k) (v k) ∧ z k = y k ∧ w k = v k := by
    have advance := gain k h
    obtain ⟨low,high⟩ := pixels k h
    have foot := RapidChoice.required motion wall loop column strip
      (paths k h) advance low high
    obtain ⟨sign,depth,pos,speed⟩ := foot.result entry code suffix wall
    exact ⟨.inr (.inr ⟨foot.height entry,sign,depth⟩),pos,speed⟩
  refine ⟨y,v,g,source,fun k h ↦ (fixed k h).1,?_⟩
  intro k h down _ range
  obtain ⟨_,pos,speed⟩ := fixed k (by omega)
  rw [← pos,← speed]
  exact calls k h (speed.symm ▸ down) (speed.symm ▸ range)

#print axioms LinkedSeries.project

/-- Observations needed to exclude ten consecutive rapid advances.
The clock argument supplying their minimum speed is independent. -/
def RapidEvidence (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  DriftEvidence rom x a b ∧ StripCode rom ∧ OffsetCode rom ∧
    (RapidWindow rom x a b ∨ RapidSeries rom x a ∨ LinkedSeries rom x a)

theorem RapidEvidence.blocked (code : PairCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom) (gravity : PlayerGravity rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (evidence : RapidEvidence rom x a b) (left : 463*256 ≤ x (a+1))
    (right : x (a+1) < 469*256) (time : a+11 ≤ b) (slack : slip x a b ≤ 223) : False := by
  obtain ⟨source,strip,offset,path⟩ := evidence
  have cap := source.limit code.movement code.wall candidate opening
  have gain (i : Nat) (lo : a+1 ≤ i) (hi : i < b) : 33 ≤ x (i+1)-x i := by
    have := slipAt cap lo hi
    omega
  suffices pixels : ∀ k < 10, 463*256 ≤ x (a+1+k+1) ∧ x (a+1+k+1) < 479*256 by
    rcases path with window | traces
    · exact window.blocked code.movement code.wall loop column strip gate offset gravity
        (by omega) gain pixels
    have series : RapidSeries rom x a := traces.elim id fun linked ↦
      linked.project code.movement code.wall loop column strip
        (fun k h ↦ gain (a+1+k) (by omega) (by omega)) pixels
    exact series.blocked code.movement code.wall loop column strip gate offset gravity
      (by omega) gain pixels
  intro k time
  have bounds (j : Nat) (limit : j ≤ 10) :
      x (a+1) ≤ x (a+1+j) ∧ x (a+1+j) ≤ x (a+1) + 256*(j : Int) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := ih (by omega)
      have := cap (a+1+j) (by omega) (by omega)
      have := gain (a+1+j) (by omega) (by omega)
      rw [← Nat.add_assoc]
      omega
  have h := bounds (k+1) (by omega)
  rw [← Nat.add_assoc] at h
  omega

def RapidCoverage (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  (SecondFoot rom x a b ∨
    (463*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧ SecondSlow rom x a b)) ∧
    RapidEvidence rom x a b

theorem RapidCoverage.excluded (code : PairCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom) (gravity : PlayerGravity rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (cover : RapidCoverage rom x a b) : False := by
  obtain ⟨feet,evidence⟩ := cover
  have info : 463*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
      b = a+12 ∧ slip x a b ≤ 192 := by
    rcases feet with foot | ⟨left,right,slow⟩
    · obtain ⟨time,slack,_⟩ := foot.tight code room short candidate opening
      have := foot.1
      exact ⟨by omega,foot.2.1,time,slack⟩
    have := (Draw.releaseLimit room candidate right).2
    obtain ⟨time,slack,_⟩ := slow.price code.movement room short candidate opening (by omega)
    exact ⟨left,right,time,slack⟩
  obtain ⟨left,right,time,slack⟩ := info
  exact evidence.blocked code loop column gate gravity candidate opening left right (by omega) (by omega)

#print axioms RapidCoverage.excluded
#print axioms RapidWindow.blocked
end Speedrun.Warps.Skid
