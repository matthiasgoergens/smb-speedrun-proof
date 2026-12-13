import Speedrun.ReleaseFoot

namespace Speedrun.Warps.Skid
open Selector NES World11.Descent World11.Jump

/-- On a positive side correction the wall return clears horizontal
speed. Only request the left probe trace before column 30 is reached. -/
def ReleaseSide (rom : ROM) (x v : Int) (state : LowerState) :=
  StripCode rom ∧ ∃ (u : CPU) (out : RAM),
    (∀ test, check rom test 36 0xdf4b u = test out) ∧
    coord out = x ∧ (velocity out).units = v ∧ coord u.ram < x ∧
    state.y = (out 0xce).toNat ∧ state.vy = out 0x9f ∧ state.mode = out 0x1d ∧
    (coord u.ram < 478*256 → ∃ s, 72 ≤ state.y ∧ state.y < 184 ∧
      let t := sideColumn s (coord u.ram/256).toNat state.y
      leftPass rom t (fun m ↦ m 0 == 1) = false ∨
        ∃ m, (∀ test, leftPass rom t test = test m) ∧ Side.Route rom 0xdd66 m u.ram) ∧
    -40 ≤ signedByte (velocity u.ram).speed ∧ 256 ≤ coord u.ram

theorem ReleaseSide.far (code : PairCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (path : ReleaseSide rom x v state) (lo : 474*256 ≤ x) :
    479*256 ≤ x ∧ 0 ≤ v ∧ v ≤ 255 := by
  obtain ⟨strip,u,out,exit,rfl,rfl,advance,_,_,_,near,range,margin⟩ := path
  refine ⟨?_,(correctedExit code.wall u out exit (by omega)).2⟩
  apply Int.le_of_not_gt
  intro early
  have pos := impede_position code.wall u range (fun z ↦ decide (z = coord out))
  rw [exit,decide_eq_decide] at pos
  have pos := pos.mp rfl
  have eq : coord out = coord u.ram + 256 := by
    unfold collisionCorrection at pos
    repeat' split at pos <;> omega
  obtain ⟨s,low,high,pass⟩ := near (by omega)
  have hit : SidePass rom (coord u.ram) (coord out)
      (sideColumn s (coord u.ram/256).toNat state.y) :=
    ⟨u,rfl,margin,range,by rw [exit]; simp,pass⟩
  exact RapidChoice.required code.movement code.wall loop column strip
    (start := coord u.ram) (stop := coord out)
    (.inr (.inl ⟨_,s,state.y,advance,low,high,hit⟩)) (by omega) (by omega) early

/-- End the free descent at l, just before landing. Include the
landing itself in the top side checks, then allow waits and a jump. -/
def TopLanding (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ l d c hold, a+1 ≤ l ∧ l < d ∧ d ≤ b ∧ a+3 ≤ d ∧
    (x l < 477*256 ∨ ∃ w : LowerState,
      117 ≤ w.y ∧ w.y < 128 ∧ TopSpan rom x a l w) ∧
    (∀ t, l ≤ t → t < d → TopStep rom (x t) (x (t+1)) 128) ∧
    1 ≤ hold ∧ hold ≤ 32 ∧
    (∀ t, d ≤ t → t < b →
      let z := (flight c 128 hold (t+1-d)).y
      120*256 ≤ z → TopStep rom (x t) (x (t+1)) (z/256).toNat) ∧
    (let last := flight c 128 hold (b-d)
     d < b → last.y < 120*256 → LastProbe rom (x b) last.y last.v)

theorem TopLanding.near (code : PairCode rom) (brick : LowerHeadCode rom)
    (side : TopCode rom) (clear : TopGeometry rom)
    (right : x (a+1) < 469*256) (cap : b ≤ a+16)
    (low : 474*256 ≤ x b) (high : x b < 484*256)
    (path : TopLanding rom x a b) : x b < 477*256 := by
  obtain ⟨l,d,c,hold,start,land,time,delay,approach,ground,lo,hi,air,last⟩ := path
  have before : x l < 477*256 := by
    rcases approach with near | ⟨w,bottom,top,span⟩
    · exact near
    exact span.before code brick start (by omega) right bottom top
  exact (stayAfterLanding side code.wall code.probe clear before time (by omega : l ≤ d)
    (by omega) lo hi low high ground air last).1

/-- A side release can be checked before a landing, on or after
the top landing, on a lower landing, or after lower jumps. -/
def SideHistory (rom : ROM) (x : Nat → Int) (a b : Nat) (u : LowerState) :=
  (117 ≤ u.y ∧ u.y < 128 ∧ TopSpan rom x a b u) ∨
  TopLanding rom x a b ∨
  (∃ y, 144 ≤ y ∧ y ≤ 180 ∧ Snapped rom y u.y u.mode) ∨
  FromLower rom u

theorem SideHistory.lower (code : PairCode rom) (brick : LowerHeadCode rom)
    (side : TopCode rom) (clear : TopGeometry rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (right : x (a+1) < 469*256) (low : 479*256 ≤ x b) (high : x b < 484*256)
    (history : SideHistory rom x a b u) : u.belowTop := by
  rcases history with ⟨lo,hi,span⟩ | landing | ⟨y,lo,hi,snap⟩ | lower
  · have := span.release code brick candidate opening right lo hi
    omega
  · have := (shortlist candidate opening).1
    have := landing.near code brick side clear right (by omega) (by omega) high
    omega
  · obtain ⟨_,base,mode⟩ := snap.result code.snap
    exact .inl ⟨mode,by omega⟩
  exact lower.inside code brick

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ReleaseSide.far
#print axioms Speedrun.Warps.Skid.SideHistory.lower
