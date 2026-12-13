import Speedrun.RecoveryScroll

namespace Speedrun.Warps.Skid.PadMotion
open Selector Selector.Background

/-- The direction witness now comes from the preceding update.
The initial push enters with a cleared speed byte. -/
def Directed (rom : ROM) (s : CPU) :=
  ∃ dir : CPU, 256 ≤ (velocity s.ram).units →
    run rom (.call 0xb14c 0xaf93) (fun m ↦ decide
      (m 0x45 = s.ram 0x45 ∧ (m 0x57 = s.ram 0x57 ∨ s.ram 0x57 = 0))) 7 0xb141 dir = true

theorem EqualMotion.stable (eq : EqualMotion m n) : Scroll.Stable m n :=
  ⟨eq.moving,.inl (BitVec.eq_of_toFin_eq (congrArg NES.Velocity.speed eq.speed))⟩

/-- Link the horizontal result to the direction routine and follow
scrolling, player sprites and background through their actual RAM
boundaries. The rest of the tick must preserve the tracked fields. -/
def Tick (rom : ROM) (s t : CPU) (guard : RAM → List Event → RAM → Prop) :=
  s.ram 14 ≠ 11 ∧ s.ram 14 ≠ 7 ∧ s.ram 0x74e ≠ 0 ∧
  s.ram 0x704 = 0 ∧ (s.ram 0x1d).toNat ≤ 2 ∧ s.ram 0x70e = 0 ∧
  ∃ (u r a h j dir : CPU) (reg : Byte) (before probe last : RAM) (es : List Event),
    play rom s u r a h j reg (fun m _ ↦ decide
      (coord m = coord dir.ram ∧ (velocity m).units = (velocity dir.ram).units ∧
       m 0x33 = dir.ram 0x33 ∧ m 0x700 = dir.ram 0x700)) = true ∧
    (∀ test, run rom (.call 0xb14c 0xaf93) test 7 0xb141 dir = test before) ∧
    Transit.Trace rom 0xb14c before probe true ∧ Collision rom probe last es ∧
    guard probe es last ∧ EqualMotion last t.ram

abbrev Active (rom : ROM) (s t : CPU) :=
  Tick rom s t (fun _ es last ↦ ReachesWall es → ¬ PushMark last)

def stepFields (rom : ROM) (s t : CPU) :=
  Linked rom (coord s.ram) (coord t.ram) (velocity s.ram).units (velocity t.ram).units
    (s.ram 0x33).toNat (t.ram 0x33).toNat (s.ram 0x700) (t.ram 0x700)

theorem directionKeeps (direction : DirectionBlock rom)
    (s : CPU) (out : ∀ test, run rom (.call 0xb14c 0xaf93) test 7 0xb141 s = test n) :
    coord s.ram = coord n ∧ (velocity s.ram).units = (velocity n).units ∧
    s.ram 0x33 = n 0x33 ∧ s.ram 0x700 = n 0x700 := by
  let test := fun m : RAM ↦ decide (coord s.ram = coord m ∧
    (velocity s.ram).units = (velocity m).units ∧ s.ram 0x33 = m 0x33 ∧ s.ram 0x700 = m 0x700)
  have ok : run rom (.call 0xb14c 0xaf93) test 7 0xb141 s = true := by
    rw [direction]
    simp only [choose]
    repeat' split
    all_goals exact decide_eq_true ⟨rfl,rfl,rfl,rfl⟩
  rw [out] at ok
  exact of_decide_eq_true ok

theorem Active.project (transit : Transit.Code rom) (pair : PairCode rom)
    (active : Active rom s t) (prior : Directed rom s) :
    stepFields rom s t ∧ Directed rom t := by
  obtain ⟨engine,normal,land,dry,state,spring,u,r,a,h,j,dir,reg,before,probe,last,es,
    seen,turn,flow,collision,after,tail⟩ := active
  have mid := flow.preserve transit
  obtain ⟨contact,face,cache,stable⟩ := collision.released pair after
  obtain ⟨pos,speed,facing,saved⟩ := directionKeeps pair.direction dir turn
  constructor
  · obtain ⟨old,known⟩ := prior
    rw [tail.pos,tail.speed] at contact
    refine .inl ⟨_,_,?_,contact⟩
    refine ⟨s,u,r,a,h,j,old,reg,engine,normal,land,dry,state,spring,rfl,rfl,rfl,rfl,known,?_⟩
    apply play_weaker pair.movement _ _ _ _ _ _ _ _ seen
    intro m b
    simp only [outcome,decide_eq_true_eq]
    rintro ⟨p,v,f,c⟩
    exact ⟨congrArg BitVec.toNat (f.trans (facing.trans (mid.face.trans (face.trans tail.face)))),
      .inl ⟨p.trans (pos.trans mid.pos),v.trans (speed.trans (congrArg NES.Velocity.units mid.speed)),
        c.trans (saved.trans (mid.cache.trans (cache.trans tail.cache)))⟩⟩
  refine ⟨dir,fun _ ↦ ?_⟩
  rw [turn,decide_eq_true_eq]
  have := mid.stable
  have := tail.stable
  unfold Scroll.Stable at *
  grind

#print axioms Active.project

/-- A complete background call whose terminal wall resets speed
and adds a pixel. The pad entry need only keep position and speed. -/
def Release (rom : ROM) (s : CPU) :=
  ∃ (m n : RAM) (es : List Event), Collision rom m n es ∧ ReachesWall es ∧ PushMark n ∧
    -40 ≤ NES.signedByte (velocity m).speed ∧
    coord n = coord s.ram ∧ (velocity n).units = (velocity s.ram).units

def speeds (frames : Nat → CPU) (i : Nat) := (velocity (frames i).ram).units
def faces (frames : Nat → CPU) (i : Nat) := ((frames i).ram 0x33).toNat
def savedByte (frames : Nat → CPU) (i : Nat) := (frames i).ram 0x700

structure Replay (rom : ROM) (x : Nat → Int) (b k : Nat) (frames : Nat → CPU) : Prop where
  start : Release rom (frames 0)
  position : ∀ i ≤ k, coord (frames i).ram = x (b+i)
  left : ∀ i < k, 128*256 ≤ x (b+i)
  room : ∀ i < k, x (b+i+1) < 16777216-256
  calls : ∀ i < k, Active rom (frames i) (frames (i+1)) ∨
    EqualMotion (frames i).ram (frames (i+1)).ram

theorem Replay.initial (pair : PairCode rom) (r : Replay rom x b k frames) :
    Chain rom x b 0 (speeds frames) (faces frames) (savedByte frames) := by
  obtain ⟨m,n,es,h,hit,mark,range,pos,speed⟩ := r.start
  obtain ⟨s,bounded,slow,seen⟩ := (h.wallExit pair hit).start pair.wall mark range
  rw [pos,speed,r.position 0 (by omega)] at seen
  exact ⟨⟨s,bounded,slow,seen⟩,by simp,by simp⟩

theorem Replay.walls (transit : Transit.Code rom) (pair : PairCode rom)
    (r : Replay rom x b k frames) :
    Walls rom x b k (speeds frames) (faces frames) (savedByte frames) := by
  have init := r.initial pair
  have dirs (i : Nat) (hi : i ≤ k) : Directed rom (frames i) := by
    induction i with
    | zero =>
      have slow := (init.start pair.wall).2
      unfold speeds at slow
      exact ⟨frames 0,by omega⟩
    | succ i ih =>
      rcases r.calls i hi with active | skip
      · exact (active.project transit pair (ih (by omega))).2
      obtain ⟨s,turn⟩ := ih (by omega)
      have spd : (frames i).ram 0x57 = (frames (i+1)).ram 0x57 :=
        BitVec.eq_of_toFin_eq (congrArg NES.Velocity.speed skip.speed)
      rw [skip.speed,skip.moving,spd] at turn
      exact ⟨s,turn⟩
  refine ⟨init,r.left,r.room,?_⟩
  intro i hi
  rw [Nat.add_assoc b i 1,← r.position _ hi,← r.position i (by omega)]
  rcases r.calls i hi with active | skip
  · exact (active.project transit pair (dirs i (by omega))).1
  exact .inr ⟨Int.le_of_eq skip.pos.symm,congrArg NES.Velocity.units skip.speed.symm,skip.cache.symm⟩

theorem Replay.firstWall (pads : Code rom) (transit : Transit.Code rom) (pair : PairCode rom)
    (r : Replay rom x b k frames) (len : 21 ≤ k)
    (obs : WallInputs rom x n a b k (speeds frames)) :
    Recovery.Trace x b 21 (credited x b (speeds frames)) (faces frames) ∧
      WorldStore.FirstWall rom x n a b :=
  let w := r.walls transit pair
  ⟨w.trace pads pair len,w.firstWall pads pair len obs⟩

#print axioms Replay.firstWall
end Speedrun.Warps.Skid.PadMotion
