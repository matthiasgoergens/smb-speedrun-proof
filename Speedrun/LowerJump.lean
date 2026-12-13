import Speedrun.LowerHead
import Speedrun.FasterFour

namespace Speedrun.Warps.Skid
open Selector NES

/-- Only integer Y, state and the vertical speed byte need to
survive between frames. Fractional inputs may vary independently. -/
structure LowerState where
  y : Nat
  mode : Byte
  vy : Byte

def LowerState.inside (u : LowerState) (base : Nat) :=
  (u.y = base ∧ u.mode = 0) ∨
  (u.y < base ∧ base ≤ u.y+5 ∧ u.mode ≠ 0 ∧ u.vy.msb = false)

/-- On takeoff check the jump and head code. On later updates
require the normal vertical adder, speed bound and preservation of
nonnegative vertical speed up to the feet. Ground waits are free. -/
def LowerMove (rom : ROM) (u : LowerState) (air : Bool) (z : Nat) (head : Byte) :=
  if u.mode = 0 then
    if air then NextAir rom u.y u.mode z ∧
      ∃ p, 472 ≤ p ∧ p ≤ 487 ∧ LowerHead rom p u.y z head
    else z = u.y
  else
    ∃ (lo : Byte) (frac : Nat),
      let v := 256*signedByte u.vy.toFin + (lo.toNat : Int)
      VerticalMove rom u.y z v frac ∧ HeightSpeed v frac ∧
      (u.vy.msb = false → head.msb = false)

/-- Below offset five either stay grounded or trace the landing.
Otherwise link the head output to the next state. The foot trace
is requested separately, only on the two fast airborne moves. -/
structure LowerUpdate (rom : ROM) (u w : LowerState) (air : Bool) where
  z : Nat
  head : Byte
  move : LowerMove rom u air z head
  land : z%16 < 5 → Snapped rom z w.y w.mode ∨
    (air = false ∧ u.mode = 0 ∧ w.mode = 0 ∧ w.y = u.y)
  keep : 5 ≤ z%16 → w.y = z ∧ w.mode ≠ 0 ∧ w.vy = head

def LowerUpdate.probes (step : LowerUpdate rom u w air) (x v : Int) :=
  5 ≤ step.z%16 → ∃ t : CPU, (t.ram 0xce).toNat = step.z ∧
    t.ram 0x9f = step.head ∧ FootTiles t ∧ FootRun rom x v t

theorem LowerMove.range (code : PairCode rom) (brick : LowerHeadCode rom)
    (row : base = 144 ∨ base = 160 ∨ base = 176)
    (start : LowerState.inside u base) (move : LowerMove rom u air z head) :
    base ≤ z+5 ∧ z ≤ base+4 ∧ (z < base → head.msb = false) ∧
    (air = true → u.mode = 0 → z < base) := by
  unfold LowerMove at move
  rcases start with ⟨pos,ground⟩ | ⟨low,high,airborne,down⟩
  · rw [ite_eq_left ground,pos,ground] at move
    cases air with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at move
      simp [move]
    | true =>
      simp only [↓reduceIte] at move
      obtain ⟨next,p,left,right,hit⟩ := move
      have rise := next.height code.jump code.gravity (by omega)
      have := hit.stopped brick left right row rise
      exact ⟨by omega,by omega,fun _ ↦ this,by intros; omega⟩
  rw [ite_eq_right airborne] at move
  obtain ⟨lo,frac,entry,speed,keep⟩ := move
  have sign : ∀ b : Byte, b.msb = false → 0 ≤ signedByte b.toFin := by decide +kernel
  have := sign u.vy down
  have bounds := entry.bounds code.gravity (by omega) (by omega) speed
  exact ⟨by omega,by omega,fun _ ↦ keep down,fun _ h ↦ (airborne h).elim⟩

theorem LowerUpdate.preserve (code : PairCode rom) (brick : LowerHeadCode rom)
    (row : base = 144 ∨ base = 160 ∨ base = 176)
    (start : LowerState.inside u base) (step : LowerUpdate rom u w air) :
    LowerState.inside w base ∧
    (air = true → u.mode = 0 → 5 ≤ step.z%16) ∧
    (step.z%16 < 5 → w.mode = 0) ∧
    (5 ≤ step.z%16 → FootBand step.z ∧ step.head.msb = false) := by
  obtain ⟨lo,hi,down,jump⟩ := step.move.range code brick row start
  by_cases land : step.z%16 < 5
  · have grounded : w.y = base ∧ w.mode = 0 := by
      rcases step.land land with snap | ⟨_,mode,zero,same⟩
      · have := snap.result code.snap
        exact ⟨by omega,this.2.2⟩
      rcases start with h | h
      · exact ⟨same.trans h.1,zero⟩
      exact (h.2.2.1 mode).elim
    exact ⟨.inl grounded,fun h m ↦ by have := jump h m; omega,
      fun _ ↦ grounded.2,fun h ↦ by omega⟩
  obtain ⟨pos,state,vy⟩ := step.keep (by omega)
  have fall := down (by omega)
  refine ⟨.inr ⟨by omega,by omega,state,vy ▸ fall⟩,by intros; omega,
    fun h ↦ (land h).elim,fun _ ↦ ⟨?_,fall⟩⟩
  unfold FootBand
  omega

/-- Begin with a landing at any of the three lower surfaces. The
number of further landings, waits and jumps is unrestricted. -/
inductive LowerHistory (rom : ROM) (base : Nat) : LowerState → Prop
  | landed (snap : Snapped rom z base mode) : LowerHistory rom base ⟨base,mode,vy⟩
  | next (past : LowerHistory rom base u) (step : LowerUpdate rom u w air) :
      LowerHistory rom base w

theorem LowerHistory.inside (code : PairCode rom) (brick : LowerHeadCode rom)
    (row : base = 144 ∨ base = 160 ∨ base = 176) (history : LowerHistory rom base u) :
    u.inside base := by
  induction history with
  | landed snap => exact .inl ⟨rfl,(snap.result code.snap).2.2⟩
  | next _ step ih => exact (step.preserve code brick row ih).1

theorem LowerUpdate.contact (code : PairCode rom) (brick : LowerHeadCode rom)
    (row : base = 144 ∨ base = 160 ∨ base = 176)
    (history : LowerHistory rom base u) (step : LowerUpdate rom u w true)
    (probe : step.probes x v) :
    FeetContact rom x v ∨ (u.mode ≠ 0 ∧ 16 ≤ step.z ∧ Snapped rom step.z w.y w.mode) := by
  have start := history.inside code brick row
  obtain ⟨_,jump,_,band⟩ := step.preserve code brick row start
  by_cases offset : 5 ≤ step.z%16
  · obtain ⟨t,y,vy,tiles,path⟩ := probe offset
    obtain ⟨whereAt,down⟩ := band offset
    exact .inl ⟨t,⟨tiles,y.symm ▸ whereAt,.inl (by rw [vy,down])⟩,path⟩
  have := (step.move.range code brick row start).1
  rcases step.land (by omega) with snap | ⟨impossible,_⟩
  · exact .inr ⟨fun h ↦ offset (jump rfl h),by omega,snap⟩
  contradiction

/-- Only the pair needs horizontal observations. Allow the first
move itself to be the landing that starts the history. -/
def LowerPair (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int) (i : Nat) :=
  ∃ (base : Nat) (w q : LowerState) (two : LowerUpdate rom w q true),
    (base = 144 ∨ base = 160 ∨ base = 176) ∧ two.probes (x (b+i+1)) (v (i+1)) ∧
    ((w.y = base ∧ ∃ z, Snapped rom z base w.mode) ∨
      ∃ (u : LowerState) (one : LowerUpdate rom u w true),
        LowerHistory rom base u ∧ one.probes (x (b+i)) (v i))

theorem LowerPair.contact (code : PairCode rom) (brick : LowerHeadCode rom)
    (pair : LowerPair rom x b v i) : PairContact rom x b v i := by
  obtain ⟨base,w,q,two,row,probe,first⟩ := pair
  have finish (past : LowerHistory rom base w) (z : Nat) (low : 16 ≤ z)
      (snap : Snapped rom z w.y w.mode) : PairContact rom x b v i := by
    have ground := (snap.result code.snap).2.2
    rcases two.contact code brick row past probe with hit | ⟨moving,_⟩
    · exact .inr ⟨z,w.y,w.mode,low,snap,.inl hit⟩
    exact (moving ground).elim
  rcases first with ⟨eq,z,snap⟩ | ⟨u,one,past,path⟩
  · have := snap.result code.snap
    apply finish _ z (by omega) (by rw [eq]; exact snap)
    cases w with
    | mk y mode vy =>
      change y = base at eq
      subst y
      exact .landed snap
  rcases one.contact code brick row past path with hit | ⟨_,low,snap⟩
  · exact .inl hit
  exact finish (.next past one) one.z low snap

theorem Escape.noLowerPair (code : PairCode rom) (brick : LowerHeadCode rom)
    (witness : Escape rom x a b v f air i) : ¬ LowerPair rom x b v i :=
  fun pair ↦ witness.unclassified (pair.contact code brick)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.LowerUpdate.preserve
#print axioms Speedrun.Warps.Skid.Escape.noLowerPair
