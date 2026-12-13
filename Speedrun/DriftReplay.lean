import Speedrun.LinkedRecovery

namespace Speedrun.Warps.Skid.PadMotion
open Selector Selector.Background NES World11.Accel

theorem Collision.exit (pair : PairCode rom) (h : Collision rom m n es) :
    BurstExit rom (coord m) (velocity m).units (coord n) (velocity n).units ∧
    m 0x33 = n 0x33 ∧ m 0x700 = n 0x700 ∧ Scroll.Stable m n := by
  obtain ⟨_,_,_,code⟩ := pair.bump.index
  rcases projectBackground code h.path h.normal h.slot h.run with ⟨same,_⟩ | ⟨exit,_⟩
  · exact ⟨.inl ⟨same.pos.symm,congrArg Velocity.units same.speed.symm⟩,
      same.face,same.cache,same.stable⟩
  have fields := exit.fields pair.wall
  refine ⟨.inr ?_,fields.1,fields.2.1,exit.direction pair.wall⟩
  obtain ⟨t,eq,out⟩ := exit
  exact ⟨t,eq.pos.symm,congrArg Velocity.units eq.speed.symm,
    fun test ↦ out (fun r ↦ test (coord r) (velocity r).units)⟩

def RawMove (rom : ROM) (s t : CPU) (p z : Int) :=
  s.ram 14 ≠ 11 ∧ s.ram 14 ≠ 7 ∧ s.ram 0x74e ≠ 0 ∧
  s.ram 0x704 = 0 ∧ (s.ram 0x1d).toNat ≤ 2 ∧ s.ram 0x70e = 0 ∧
  ∃ (u r a h j : CPU) (reg : Byte), play rom s u r a h j reg (fun m _ ↦ decide
    (coord m = p ∧ (velocity m).units = z ∧ m 0x33 = t.ram 0x33 ∧ m 0x700 = t.ram 0x700)) = true

theorem Tick.preCollision (transit : Transit.Code rom) (pair : PairCode rom)
    (active : Tick rom s t predicate) : Directed rom t ∧
    ∃ (probe last : RAM) (es : List Event), RawMove rom s t (coord probe) (velocity probe).units ∧
      Collision rom probe last es ∧ predicate probe es last ∧ EqualMotion last t.ram := by
  obtain ⟨engine,normal,land,dry,state,spring,u,r,a,h,j,dir,reg,before,probe,last,es,
    seen,turn,flow,collision,mark,tail⟩ := active
  have mid := flow.preserve transit
  obtain ⟨_,face,cache,stable⟩ := collision.exit pair
  obtain ⟨pos,speed,facing,saved⟩ := directionKeeps pair.direction dir turn
  refine ⟨⟨dir,fun _ ↦ ?_⟩,_,_,_,⟨engine,normal,land,dry,state,spring,u,r,a,h,j,reg,?_⟩,collision,mark,tail⟩
  · rw [turn,decide_eq_true_eq]
    have := mid.stable
    have := tail.stable
    unfold Scroll.Stable at *
    grind
  rw [← mid.pos,← mid.speed,← pos,← speed,← tail.face,← face,← mid.face,← facing,
    ← tail.cache,← cache,← mid.cache,← saved]
  exact seen

theorem Tick.raw (transit : Transit.Code rom) (pair : PairCode rom)
    (active : Tick rom s t predicate) : Directed rom t ∧
    ∃ p z, RawMove rom s t p z ∧ BurstExit rom p z (coord t.ram) (velocity t.ram).units := by
  obtain ⟨dir,m,n,es,raw,collision,_,tail⟩ := active.preCollision transit pair
  have exit := (collision.exit pair).1
  rw [tail.pos,tail.speed] at exit
  exact ⟨dir,_,_,raw,exit⟩

theorem RawMove.update (code : MotionCode rom) (raw : RawMove rom s t p z)
    (prior : Directed rom s) :
    Update rom (coord s.ram) p (velocity s.ram).units z (s.ram 0x33).toNat (t.ram 0x33).toNat
      (s.ram 0x700) (t.ram 0x700) := by
  obtain ⟨engine,normal,land,dry,state,spring,u,r,a,h,j,reg,seen⟩ := raw
  obtain ⟨old,known⟩ := prior
  refine ⟨s,u,r,a,h,j,old,reg,engine,normal,land,dry,state,spring,rfl,rfl,rfl,rfl,known,?_⟩
  apply play_weaker code _ _ _ _ _ _ _ _ seen
  intro m b
  simp only [outcome,decide_eq_true_eq]
  rintro ⟨q,v,f,c⟩
  exact ⟨congrArg BitVec.toNat f,.inl ⟨q,v,c⟩⟩

theorem RawMove.burst (code : Code rom) (pair : PairCode rom) (raw : RawMove rom s t p z)
    (prior : Directed rom s) (input : Consistent (velocity s.ram).units (s.ram 0x700))
    (left : 128*256 ≤ coord s.ram) (pos : 256 ≤ (velocity s.ram).units)
    (exit : BurstExit rom p z (coord t.ram) (velocity t.ram).units) :
    BurstCall rom (coord s.ram) (coord t.ram) (velocity s.ram).units (velocity t.ram).units
      (s.ram 0x33).toNat (t.ram 0x33).toNat := by
  obtain ⟨engine,normal,land,dry,state,spring,u,r,a,h,j,reg,seen⟩ := raw
  obtain ⟨old,known⟩ := prior
  let frame : Frame := ⟨coord s.ram,velocity s.ram,(s.ram 0x33).toNat,(s.ram 0x45).toNat,
    (s.ram 0x703).toNat,(s.ram 0x783).toNat+1,false⟩
  let pad := readInput s.ram
  have e : Ordinary s.ram frame := by
    refine ⟨⟨input.2 pos,rfl,rfl,rfl⟩,engine,normal,land,dry,?_,rfl⟩
    intro bad
    rw [bad] at state
    contradiction
  have ready : frame.Ready := by
    refine ⟨?_,fun _ ↦ congrArg BitVec.toNat (positiveDirection pair.direction old s (known pos) pos)⟩
    change (velocity s.ram).bounded false
    have range := input.1
    unfold Velocity.units at range
    unfold Velocity.bounded speedLimit
    simp
    omega
  have exactMove : play rom s u r a h j reg (fun m _ ↦ decide
      ((m 0x33).toNat = (t.ram 0x33).toNat ∧ coord m = p ∧ (velocity m).units = z)) = true := by
    apply play_weaker pair.movement _ _ _ _ _ _ _ _ seen
    intro m b
    simp only [decide_eq_true_eq]
    rintro ⟨q,v,f,_⟩
    exact ⟨congrArg BitVec.toNat f,q,v⟩
  obtain ⟨m,vel,table,face,mask,free,start,result⟩ := decoded code s u r a h j reg frame e rfl exactMove
  have bound : (m 12 &&& m 0x490).toNat < 4 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left (by rw [mask]; exact pad.mask.isLt)
  refine ⟨{j with ram := m},reg,frame,pad,⟨_,bound⟩,p,z,ready,rfl,rfl,vel,
    congrArg BitVec.toNat face,mask,rfl,free.trans spring,start,left,
    ⟨frame.mode pad,frame.fast,frame.turn,?_,table⟩,fun _ ↦ table,?_,exit,by simp,trivial⟩
  · unfold Frame.mode
    repeat' split
    all_goals decide
  exact result


private theorem consistentExit (wall : ImpedeBlock rom)
    (exit : BurstExit rom p z y w) (input : Consistent z saved) : Consistent w saved := by
  rcases exit with ⟨_,rfl⟩ | ⟨t,_,rfl,out⟩
  · exact input
  let test := fun (_ v : Int) ↦ decide (v = (velocity t.ram).units ∨ 0 ≤ v ∧ v ≤ 255)
  have reset (a b c : Byte) :
      test (coord (blockSide (push t.ram a b) c))
        (velocity (blockSide (push t.ram a b) c)).units = true := by
    apply decide_eq_true
    right
    change 0 ≤ (0 : Int) + (t.ram 0x705).toNat ∧ (0 : Int) + (t.ram 0x705).toNat ≤ 255
    omega
  have keep (c : Byte) :
      test (coord (blockSide t.ram c)) (velocity (blockSide t.ram c)).units = true :=
    decide_eq_true (.inl rfl)
  have result := out test
  rw [wall] at result
  simp only [choose,reset,keep,ite_self] at result
  rcases of_decide_eq_true result.symm with rfl|slow
  · exact input
  exact ⟨by omega,by omega⟩

def Prepared (rom : ROM) (s : CPU) :=
  Directed rom s ∧ Consistent (velocity s.ram).units (s.ram 0x700)

theorem Tick.drift (code : Code rom) (transit : Transit.Code rom) (pair : PairCode rom)
    (tick : Tick rom s t predicate) (input : Prepared rom s)
    (left : 128*256 ≤ coord s.ram) (right : coord t.ram < 16777216-256) :
    Prepared rom t ∧ BurstStep (coord s.ram) (coord t.ram) (velocity s.ram).units
      (velocity t.ram).units (s.ram 0x33).toNat (t.ram 0x33).toNat := by
  obtain ⟨dir,p,z,raw,exit⟩ := tick.raw transit pair
  obtain ⟨out,gain,dist,_⟩ :=
    (raw.update pair.movement input.1).travel code pair.movement (by omega) input.2
  refine ⟨⟨dir,consistentExit pair.wall exit out⟩,?_⟩
  by_cases pos : 256 ≤ (velocity s.ram).units
  · exact (raw.burst code pair input.1 input.2 left pos exit).bound pair.movement pair.wall
  have range := out.1
  have cases := exit.cases pair.wall range.1
  have bounds (m : RAM) : 0 ≤ coord m ∧ coord m < 16777216 := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin]
    omega
  have := bounds t.ram
  have pre : 0 ≤ p := by
    rcases exit with ⟨eq,_⟩ | ⟨u,eq,_⟩
    · omega
    rw [← eq]
    exact (bounds u.ram).1
  refine ⟨z,⟨gain,by omega,by omega⟩,?_,?_,?_,by omega⟩
  all_goals omega

#print axioms Tick.drift

theorem RawMove.cap (code : Code rom) (mc : MotionCode rom) (raw : RawMove rom s t p z)
    (bounded : (velocity s.ram).bounded false) (left : 640 ≤ coord s.ram) :
    p - coord s.ram ≤ 640 ∧ -40 ≤ z / 256 := by
  obtain ⟨engine,normal,land,dry,state,spring,u,r,a,h,j,reg,seen⟩ := raw
  have free : s.ram 0x1d ≠ 3 := by intro bad; rw [bad] at state; contradiction
  have exactMove : play rom s u r a h j reg (fun m _ ↦
      decide (coord m = p ∧ (velocity m).units = z)) = true := by
    apply play_weaker mc _ _ _ _ _ _ _ _ seen
    intro m b
    simp only [decide_eq_true_eq]
    exact fun h ↦ ⟨h.1,h.2.1⟩
  obtain ⟨m,air,vel,⟨pace,fast,turn,_,table⟩,mask,_,_,start,result⟩ :=
    loose code s u r a h j reg engine normal land dry free exactMove
  let buttons : Fin 4 := ⟨(m 12 &&& m 0x490).toNat,by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left mask⟩
  have base : (velocity m).bounded false := by
    rcases vel with e|e <;> rw [e]
    · exact bounded
    unfold Velocity.bounded; decide
  obtain ⟨right,final⟩ := nextSpeed_bounded air {j with ram := m} buttons base
    ⟨pace,fast,false,turn,table⟩
  unfold coord at result start left ⊢
  rw [motion_result mc air _ reg buttons rfl right
    (fun q v ↦ decide (q.position.units = p ∧ v.units = z)),decide_eq_true_eq] at result
  dsimp only at result final
  obtain ⟨rfl,rfl⟩ := result
  have lower : -40 ≤ signedByte (nextSpeed m air buttons).speed := final.1
  rw [← start]
  refine ⟨PlayerX.playerMove_cap _ _ _ final.2 (by omega),?_⟩
  unfold Velocity.units
  omega

def ImpactMark (_ : RAM) (es : List Event) (last : RAM) :=
  ReachesWall es ∧ last 0 = 255 ∧ last 0x57 = 0

theorem WallExit.impact (wall : ImpedeBlock rom) (exit : WallExit rom m n)
    (high : n 0 = 255) (zero : n 0x57 = 0) (room : coord n < 16777216-256) :
    coord n = coord m - 256 := by
  obtain ⟨s,eq,out⟩ := exit
  rw [eq.pos]
  have side : s.ram 0 = 1 := by
    apply Classical.byContradiction
    intro ne
    have branch : inv (equal (s.ram 0 - 1) 0) = true := by
      generalize s.ram 0 = b at ne ⊢
      revert b
      decide +kernel
    have h := out (fun r ↦ r 0 == 255 && r 0x57 == 0)
    rw [wall] at h
    simp only [choose,branch,↓reduceIte,high,zero,beq_self_eq_true,Bool.and_self] at h
    split at h
    · rename_i pos
      have z : s.ram 0x57 = 0 := (Bool.and_eq_true _ _ |>.mp h).2 |> beq_iff_eq.mp
      rw [z] at pos
      simp [inv] at pos
      exact (by decide : (255#8).msb ≠ false) pos
    have impossible : ((0 : Byte) == 255) = true := (Bool.and_eq_true _ _ |>.mp h).1
    exact (by decide : ((0 : Byte) == 255) ≠ true) impossible
  have h := out (fun r ↦ decide (coord r = coord n ∧ (velocity r).units = (velocity n).units))
  have e := right_wall wall s (fun p w _ ↦ decide (p = coord n ∧ w = (velocity n).units))
  rw [sameStore s 0 1 side] at e
  rw [e] at h
  have speed : 0 ≤ (velocity n).units := by simp [velocity,Velocity.units,signedByte,zero]
  have bounds : 0 ≤ coord s.ram ∧ coord s.ram < 16777216 := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin]
    omega
  simp only [and_self,decide_true] at h
  split at h <;> rw [decide_eq_true_eq] at h <;> omega


theorem Tick.hit (code : Code rom) (transit : Transit.Code rom) (pair : PairCode rom)
    (tick : Tick rom s t ImpactMark) (bounded : (velocity s.ram).bounded false)
    (left : 640 ≤ coord s.ram) (room : coord t.ram < 16777216-256) :
    coord t.ram - coord s.ram ≤ 384 ∧ (velocity t.ram).units ≤ 255 ∧ Prepared rom t := by
  obtain ⟨dir,m,n,es,raw,collision,⟨wall,high,zero⟩,tail⟩ := tick.preCollision transit pair
  have cap := (raw.cap code pair.movement bounded left).1
  have correction := (collision.wallExit pair wall).impact pair.wall high zero (tail.pos ▸ room)
  have slow : 0 ≤ (velocity n).units ∧ (velocity n).units ≤ 255 := by
    simp [velocity,Velocity.units,signedByte,zero]
    omega
  rw [tail.speed] at slow
  exact ⟨by have := tail.pos; omega,slow.2,dir,by omega,by omega⟩

theorem Tick.release (code : Code rom) (transit : Transit.Code rom) (pair : PairCode rom)
    (tick : Tick rom s t predicate) (input : Prepared rom s) (left : 640 ≤ coord s.ram)
    (marked : ∀ probe es last, predicate probe es last → ReachesWall es ∧ PushMark last) :
    Release rom t := by
  obtain ⟨_,m,n,es,raw,collision,ok,tail⟩ := tick.preCollision transit pair
  obtain ⟨wall,mark⟩ := marked m es n ok
  have bounded : (velocity s.ram).bounded false := by
    have range := input.2.1
    unfold Velocity.units at range
    unfold Velocity.bounded speedLimit
    simp
    omega
  have low := (raw.cap code pair.movement bounded left).2
  unfold Velocity.units at low
  exact ⟨m,n,es,collision,wall,mark,by omega,tail.pos,congrArg Velocity.units tail.speed⟩

#print axioms Tick.hit
#print axioms Tick.release

abbrev DriftGuard := Nat → RAM → List Event → RAM → Prop

/-- Absolute pad-entry states for one recorded impact and recovery.
The last drift tick must itself produce the recovery push. -/
structure Segment (rom : ROM) (x : Nat → Int) (a b k : Nat) (frames : Nat → CPU)
    (driftGuard : DriftGuard := fun _ _ _ _ ↦ True) : Prop where
  duration : a+2 ≤ b
  position : ∀ i, a ≤ i → i ≤ b+k → coord (frames i).ram = x i
  bounded : (velocity (frames a).ram).bounded false
  impact : Tick rom (frames a) (frames (a+1)) ImpactMark
  drift : ∀ i, a+1 ≤ i → i < b → Tick rom (frames i) (frames (i+1))
    (fun m es last ↦ (i+1 = b → ReachesWall es ∧ PushMark last) ∧ driftGuard i m es last)
  recovery : ∀ i, b ≤ i → i < b+k → Active rom (frames i) (frames (i+1)) ∨
    EqualMotion (frames i).ram (frames (i+1)).ram

def shiftFrames (frames : Nat → CPU) (b i : Nat) := frames (b+i)

theorem Segment.driftData (code : Code rom) (transit : Transit.Code rom) (pair : PairCode rom)
    (seg : Segment rom x a b k frames driftGuard)
    (bounds : ∀ i, a ≤ i → i ≤ b+k → 128*256 ≤ x i ∧ x i < 16777216-256) :
    x (a+1) - x a ≤ 384 ∧ speeds frames (a+1) ≤ 255 ∧
    (∀ i, a+1 ≤ i → i ≤ b → Prepared rom (frames i)) ∧
    BurstSteps x (speeds frames) (faces frames) (a+1) b := by
  have time := seg.duration
  have margin (i : Nat) (lo : a ≤ i) (hi : i ≤ b+k) :
      128*256 ≤ coord (frames i).ram ∧ coord (frames i).ram < 16777216-256 := by
    rw [seg.position i lo hi]
    exact bounds i lo hi
  obtain ⟨hit,slow,ready⟩ := seg.impact.hit code transit pair seg.bounded
    (by have := margin a (by omega) (by omega); omega) (margin (a+1) (by omega) (by omega)).2
  rw [seg.position _ (by omega) (by omega),seg.position _ (by omega) (by omega)] at hit
  have prepared (i : Nat) (lo : a+1 ≤ i) (hi : i ≤ b) : Prepared rom (frames i) := by
    induction lo with
    | refl => exact ready
    | @step i low ih =>
      change a+1 ≤ i at low
      exact ((seg.drift i low hi).drift code transit pair (ih (by omega))
        (margin i (by omega) (by omega)).1 (margin (i+1) (by omega) (by omega)).2).1
  refine ⟨hit,slow,prepared,?_⟩
  · intro i lo hi
    have step := ((seg.drift i lo (by omega)).drift code transit pair
      (prepared i lo (by omega)) (margin i (by omega) (by omega)).1
      (margin (i+1) (by omega) (by omega)).2).2
    rw [seg.position _ (by omega) (by omega),seg.position _ (by omega) (by omega)] at step
    exact step

theorem Segment.project (code : Code rom) (transit : Transit.Code rom) (pair : PairCode rom)
    (seg : Segment rom x a b k frames driftGuard)
    (bounds : ∀ i, a ≤ i → i ≤ b+k → 128*256 ≤ x i ∧ x i < 16777216-256) :
    x (a+1) - x a ≤ 384 ∧ FreezeSearch.MotionPrefix x a b ∧
    Replay rom x b k (shiftFrames frames b) := by
  have time := seg.duration
  obtain ⟨hit,slow,prepared,steps⟩ := seg.driftData code transit pair bounds
  refine ⟨hit,⟨speeds frames,faces frames,slow,fun i lo hi ↦ steps i lo (by omega)⟩,?_,?_,?_,?_,?_⟩
  · have last := (seg.drift (b-1) (by omega) (by omega)).release code transit pair
      (prepared _ (by omega) (by omega))
      (by rw [seg.position _ (by omega) (by omega)]; have := bounds (b-1) (by omega) (by omega); omega)
      (fun _ _ _ h ↦ h.1 (by omega))
    rw [show b-1+1=b by omega] at last
    exact last
  · intro i hi
    exact seg.position _ (by omega) (by omega)
  · intro i hi
    exact (bounds _ (by omega) (by omega)).1
  · intro i hi
    exact (bounds _ (by omega) (by omega)).2
  intro i hi
  exact seg.recovery (b+i) (by omega) (by omega)

open Offsets

/-- A competitive room has too little slack to get near page 0
after reaching this wall, or near the upper coordinate wrap. -/
theorem segmentBounds {x : Nat → Int} (start : x 0 ≤ (40*256 : Int))
    (cap : ∀ i < n, x (i+1) ≤ x i + 640) (pipe : 1348*256 ≤ x n)
    (early : n ≤ 576) (hit : 466*256 ≤ x (a+1)) (duration : a+2 ≤ b) (finish : b+k ≤ n)
    (i : Nat) (lo : a ≤ i) (hi : i ≤ b+k) :
    128*256 ≤ x i ∧ x i < 16777216-256 := by
  have := mono cap (a := 0) (b := a+1) (by omega) (by omega)
  have := mono cap (a := 0) (b := i) (by omega) (by omega)
  have := mono cap (a := i) (b := n) (by omega) (by omega)
  unfold lost at *
  omega

#print axioms Segment.project
#print axioms segmentBounds

/-- When neither correction mark is present, even a wall call
preserves the full projected state. No speed bound is needed. -/
theorem WallExit.pass (wall : ImpedeBlock rom) (exit : WallExit rom m n)
    (noPush : ¬ PushMark n) (noImpact : ¬ (n 0 = 255 ∧ n 0x57 = 0)) :
    EqualMotion m n := by
  obtain ⟨s,eq,out⟩ := exit
  let test := fun r : RAM ↦ decide (coord r = coord n ∧ r 0x57 = n 0x57 ∧
    r 0x705 = n 0x705 ∧ r 0x33 = n 0x33 ∧ r 0x700 = n 0x700 ∧
    r 0x45 = n 0x45 ∧ r 0 = n 0 ∧ r 0x785 = n 0x785)
  have ok : check rom test 36 0xdf4b s = true := by
    rw [out]
    simp [test]
  have keep (d : Byte) (h : test (blockSide s.ram d) = true) : EqualMotion m n := by
    obtain ⟨pos,speed,force,face,cache,moving,_⟩ := of_decide_eq_true h
    have spd : s.ram 0x57 = n 0x57 := speed
    have frc : s.ram 0x705 = n 0x705 := force
    exact eq.trans ⟨pos,by simp only [velocity,spd,frc],face,cache,moving⟩
  rw [wall] at ok
  simp only [choose] at ok
  split at ok <;> split at ok
  · exact keep _ ok
  · obtain ⟨_,z,_,_,_,_,a,b⟩ := of_decide_eq_true ok
    exact (noPush ⟨a.symm,b.symm,z.symm⟩).elim
  · exact keep _ ok
  obtain ⟨_,z,_,_,_,_,a,_⟩ := of_decide_eq_true ok
  exact (noImpact ⟨a.symm,z.symm⟩).elim

#print axioms WallExit.pass
end Speedrun.Warps.Skid.PadMotion
