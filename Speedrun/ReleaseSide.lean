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
  ∃ l d c hold, a+1 ≤ l ∧ l < d ∧ d ≤ b ∧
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
  obtain ⟨l,d,c,hold,start,land,time,approach,ground,lo,hi,air,last⟩ := path
  have before : x l < 477*256 := by
    rcases approach with near | ⟨w,bottom,top,span⟩
    · exact near
    exact span.before code brick start (by omega) right bottom top
  exact (stayAfterLanding side code.wall code.probe clear before time (by omega : l ≤ d)
    (by omega) lo hi low high ground air last).1

/-- A negative velocity after a positive number of free updates
puts the player strictly above the launch surface. -/
theorem aboveLaunch (c : Class) (origin : Int) (hold n : Nat)
    (age : 0 < n) (up : (flight c origin hold n).v < 0) :
    (flight c origin hold n).y < origin*256 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [flight] at up ⊢
    have rate : 96 ≤ minimum c := by cases c <;> decide
    obtain ⟨pos,_,fall⟩ := update c (flight c origin hold k) 1 (by omega)
    have neg : (flight c origin hold k).v < 0 := by
      apply Int.lt_of_not_ge
      intro h
      have := fall h
      omega
    rw [pos]
    by_cases zero : k = 0
    · subst k
      change origin*256 + (flight c origin hold 0).v < origin*256
      omega
    have := ih (by omega) neg
    omega

/-- Free flight to the lower rows from any surface at or above
the top. A descending probe in the landing offsets must follow
the ordinary snap path. Else retain height, sign and airborne mode. -/
def FreeArrival (rom : ROM) (u : LowerState) :=
  ∃ c origin hold n y, origin ≤ 128 ∧ 0 < n ∧
    (flight c origin hold n).y/256 = (y : Nat) ∧ 128 ≤ y ∧ y ≤ 180 ∧
    (0 ≤ (flight c origin hold n).v →
      (y%16 < 5 → Snapped rom y u.y u.mode) ∧
      (5 ≤ y%16 → u.y = y ∧ u.mode ≠ 0 ∧ u.vy.msb = false))

theorem FreeArrival.result (code : PairCode rom) (entry : FreeArrival rom u) :
    (u.y = 128 ∧ u.mode = 0) ∨ u.belowTop := by
  obtain ⟨c,o,h,n,y,base,age,pos,lo,hi,link⟩ := entry
  have down : 0 ≤ (flight c o h n).v := by
    apply Int.le_of_not_gt
    intro up
    have := aboveLaunch c o h n age up
    omega
  obtain ⟨snap,keep⟩ := link down
  by_cases land : y%16 < 5
  · obtain ⟨_,eq,mode⟩ := (snap land).result code.snap
    by_cases top : u.y = 128
    · exact .inl ⟨top,mode⟩
    exact .inr (.inl ⟨mode,by omega⟩)
  obtain ⟨eq,moving,sign⟩ := keep (by omega)
  exact .inr (.inr ⟨moving,by omega,by omega,sign⟩)

/-- A side release can be checked before a landing, on or after
the top landing, on a lower landing, or after lower jumps. -/
def SideHistory (rom : ROM) (x : Nat → Int) (a b : Nat) (u : LowerState) :=
  (117 ≤ u.y ∧ u.y < 128 ∧ TopSpan rom x a b u) ∨
  TopLanding rom x a b ∨
  (∃ y, 144 ≤ y ∧ y ≤ 180 ∧ Snapped rom y u.y u.mode) ∨
  FromLower rom u ∨
  (FreeArrival rom u ∧ (u.y = 128 → u.mode = 0 → TopLanding rom x a b))

theorem SideHistory.lower (code : PairCode rom) (brick : LowerHeadCode rom)
    (side : TopCode rom) (clear : TopGeometry rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (right : x (a+1) < 469*256) (low : 479*256 ≤ x b) (high : x b < 484*256)
    (history : SideHistory rom x a b u) : u.belowTop := by
  have impossible (landing : TopLanding rom x a b) : False := by
    have := (shortlist candidate opening).1
    have := landing.near code brick side clear right (by omega) (by omega) high
    omega
  rcases history with ⟨lo,hi,span⟩ | landing | ⟨y,lo,hi,snap⟩ | lower | ⟨arrival,top⟩
  · have := span.release code brick candidate opening right lo hi
    omega
  · exact (impossible landing).elim
  · obtain ⟨_,base,mode⟩ := snap.result code.snap
    exact .inl ⟨mode,by omega⟩
  · exact lower.inside code brick
  exact (arrival.result code).resolve_left fun h ↦ impossible (top h.1 h.2)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ReleaseSide.far
#print axioms Speedrun.Warps.Skid.SideHistory.lower
