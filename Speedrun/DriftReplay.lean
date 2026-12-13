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

theorem Tick.raw (transit : Transit.Code rom) (pair : PairCode rom)
    (active : Tick rom s t predicate) : Directed rom t ∧
    ∃ p z, RawMove rom s t p z ∧ BurstExit rom p z (coord t.ram) (velocity t.ram).units := by
  obtain ⟨engine,normal,land,dry,state,spring,u,r,a,h,j,dir,reg,before,probe,last,es,
    seen,turn,flow,collision,_,tail⟩ := active
  have mid := flow.preserve transit
  obtain ⟨contact,face,cache,stable⟩ := collision.exit pair
  obtain ⟨pos,speed,facing,saved⟩ := directionKeeps pair.direction dir turn
  rw [tail.pos,tail.speed] at contact
  refine ⟨⟨dir,fun _ ↦ ?_⟩,_,_,⟨engine,normal,land,dry,state,spring,u,r,a,h,j,reg,?_⟩,contact⟩
  · rw [turn,decide_eq_true_eq]
    have := mid.stable
    have := tail.stable
    unfold Scroll.Stable at *
    grind
  rw [← mid.pos,← mid.speed,← pos,← speed,← tail.face,← face,← mid.face,← facing,
    ← tail.cache,← cache,← mid.cache,← saved]
  exact seen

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

end Speedrun.Warps.Skid.PadMotion
