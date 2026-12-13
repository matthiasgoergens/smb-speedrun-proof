import Speedrun.CornerReset

namespace Speedrun.Warps.Skid
open Selector NES

def LowerState.topFall (u : LowerState) :=
  u.mode ≠ 0 ∧ 117 ≤ u.y ∧ u.y ≤ 127 ∧ u.vy.msb = false

/-- From the top foot band one downward update either remains
in that band or snaps to the top surface at 128. -/
theorem LowerUpdate.topFall (code : PairCode rom) (start : LowerState.topFall u)
    (step : LowerUpdate rom u w air) :
    (w.topFall ∧ step.z = w.y ∧ step.head.msb = false) ∨
      (w.y = 128 ∧ w.mode = 0) := by
  obtain ⟨moving,lo,hi,down⟩ := start
  have move := step.move
  rw [LowerMove,ite_eq_right moving] at move
  obtain ⟨low,frac,vertical,speed,keep⟩ := move
  have sign : ∀ d : Byte, d.msb = false → 0 ≤ signedByte d.toFin := by decide
  have := sign _ down
  obtain ⟨_,cap,fall,_⟩ := vertical.bounds code.gravity (by omega) (by omega) speed
  have floor := fall (by omega)
  by_cases land : step.z%16 < 5
  · rcases step.land land with snap | ⟨_,bad,_⟩
    · obtain ⟨_,height,mode⟩ := snap.result code.snap
      exact .inr ⟨by omega,mode⟩
    exact (moving bad).elim
  obtain ⟨pos,mode,vy⟩ := step.keep (by omega)
  exact .inl ⟨⟨mode,by omega,by omega,vy ▸ keep down⟩,pos.symm,keep down⟩

open World11.Descent World11.Jump

/-- Evidence on a launch update. The class and hold length are free.
Only initial moves still close to the surface need side probes. -/
def TopTakeoff (rom : ROM) (x : Nat → Int) (d b : Nat) :=
  ∃ c hold, 1 ≤ hold ∧ hold ≤ 32 ∧
    (∀ t, d ≤ t → t < b →
      let z := (flight c 128 hold (t+1-d)).y
      120*256 ≤ z → TopStep rom (x t) (x (t+1)) (z/256).toNat) ∧
    (let last := flight c 128 hold (b-d)
     last.y < 120*256 → LastProbe rom (x b) last.y last.v)

def LowerState.onTop (u : LowerState) := u.y = 128 ∧ u.mode = 0

/-- Select waiting or taking off at each grounded state independently.
An airborne release never needs to specify a landing or launch time. -/
def GroundSteps (rom : ROM) (x : Nat → Int) (u : Nat → LowerState) (r b : Nat) :=
  ∀ t, r ≤ t → t < b → (u t).onTop →
    ((u (t+1)).onTop ∧ TopStep rom (x t) (x (t+1)) 128) ∨ TopTakeoff rom x t b

theorem GroundSteps.near (code : PairCode rom) (side : TopCode rom)
    (clear : TopGeometry rom) (steps : GroundSteps rom x u r b)
    (start : r ≤ l) (time : l ≤ b) (duration : b ≤ l+14)
    (ground : (u l).onTop) (before : x l < 477*256)
    (low : 477*256 ≤ x b) (high : x b < 484*256) : False := by
  have wait (t : Nat) (h : l ≤ t) (endTime : t ≤ b) :
      (u t).onTop ∧ x t < 477*256 := by
    induction h with
    | refl => exact ⟨ground,before⟩
    | @step t h ih =>
      change l ≤ t at h
      obtain ⟨base,near⟩ := ih (by omega)
      rcases steps t (by omega) endTime base with ⟨next,step⟩ | ⟨c,hold,lo,hi,air,last⟩
      · exact ⟨next,step.stays side code.wall near (by decide) (by decide)⟩
      have := (stayAfterLanding side code.wall code.probe clear near (by omega : t ≤ b)
        (Nat.le_refl t) (by omega) lo hi (by omega) high (by intros; omega)
        air (fun _ ↦ last)).1
      omega
  have := (wait b time (by omega)).2
  omega

/-- The first state is just after the crossing. Only consecutive
top falls use packed vertical coordinates. The phase check is needed
only for the slowest medium jump near its apex. -/
structure DriftWalk (rom : ROM) (x : Nat → Int) (u : Nat → LowerState)
    (r b : Nat) (y v : Nat → Int) (g : Int) : Prop where
  lower : ∀ t, r ≤ t → t < b → (u t).belowTop →
    (∃ air, Nonempty (LowerUpdate rom (u t) (u (t+1)) air)) ∨
      EarlyTakeoff rom x t b ∨ CornerJump rom x u t b ∨ CornerFlight rom x u t b ∨
      CornerReset rom x u t b
  top : ∀ t, r ≤ t → t < b → (u t).topFall →
    (∃ air, Nonempty (LowerUpdate rom (u t) (u (t+1)) air)) ∧
    ((u (t+1)).onTop → TopStep rom (x t) (x (t+1)) 128)
  ground : GroundSteps rom x u r b
  rate : 96 ≤ g
  first : (u r).topFall → 0 ≤ v r
  phase : (u r).topFall → g ≤ 100 → v r ≤ 15 →
    ∃ origin holding, SafeOrigin 7 origin ∧ MediumFlight origin holding (y r) (v r)
  pixel : ∀ t, r ≤ t → t ≤ b → (u t).topFall → y t / 256 = (u t).y
  gravity : ∀ t, r ≤ t → t < b → (u t).topFall → (u (t+1)).topFall →
    y t + v t ≤ y (t+1) ∧ min 1024 (v t + g) ≤ v (t+1)

theorem DriftWalk.near (code : PairCode rom) (side : TopCode rom)
    (clear : TopGeometry rom) (walk : DriftWalk rom x u r b y v g)
    (limit : ∀ t, r ≤ t → t < b → x (t+1) - x t ≤ 256)
    (start : (u r).topFall) (first : x r < 470*256)
    (time : r ≤ b) (duration : b ≤ r+14)
    (low : 477*256 ≤ x b) (high : x b < 484*256) : False := by
  have live (t : Nat) (beg : r ≤ t) (endTime : t ≤ b) :
      (u t).topFall ∧ x t < 477*256 ∧ x t ≤ x r + 256*((t : Int)-r) ∧
      (∀ j, r ≤ j → j ≤ t → (u j).topFall) := by
    induction beg with
    | refl =>
      exact ⟨start,by omega,by omega,fun j a c ↦ by rw [show j = r by omega]; exact start⟩
    | @step t beg ih =>
      change r ≤ t at beg
      rw [Nat.succ_eq_add_one]
      obtain ⟨fall,near,bound,prior⟩ := ih (by omega)
      obtain ⟨⟨air,⟨step⟩⟩,land⟩ := walk.top t beg endTime fall
      rcases step.topFall code fall with ⟨next,_,_⟩ | base
      · have all (j : Nat) (a : r ≤ j) (c : j ≤ t+1) : (u j).topFall := by
          by_cases eq : j = t+1
          · exact eq.symm ▸ next
          exact prior j a (by omega)
        have cap := limit t beg endTime
        refine ⟨next,?_,by omega,all⟩
        have short : DescentPair r (t+1) := by
          have p := walk.pixel r (by omega) (by omega) start
          have q := walk.pixel (t+1) (by omega) endTime next
          have := start.2.1
          have := next.2.2.1
          refine ⟨y,v,7,g,walk.rate,walk.first start,by omega,by omega,?_,walk.phase start⟩
          intro j a c
          exact walk.gravity j a (by omega) (all j a (by omega)) (all _ (by omega) c)
        have := short.close
        omega
      have stuck := (land base).stays side code.wall near (by decide) (by decide)
      exact (walk.ground.near code side clear (by omega : r ≤ t+1) endTime
        (by omega) base stuck low high).elim
  have := (live b time (by omega)).2.1
  omega

theorem DriftWalk.staysLower (code : PairCode rom) (brick : LowerHeadCode rom)
    (walk : DriftWalk rom x u r b y v g) (start : (u r).belowTop)
    (time : r ≤ b) (blocked : ∀ t, r ≤ t → t < b → ¬ EarlyTakeoff rom x t b)
    (resume : ∀ t, r ≤ t → t < b → (u t).belowTop →
      (CornerJump rom x u t b ∨ CornerFlight rom x u t b ∨ CornerReset rom x u t b) →
      ∃ l, t < l ∧ l ≤ b ∧ (u l).belowTop) :
    (u b).belowTop := by
  suffices ∀ n t, b-t ≤ n → r ≤ t → t ≤ b → (u t).belowTop → (u b).belowTop from
    this (b-r) r (by omega) (by omega) time start
  intro n
  induction n with
  | zero =>
    intro t len beg finish here
    rwa [show b = t by omega]
  | succ n ih =>
    intro t len beg finish here
    by_cases eq : t = b
    · exact eq ▸ here
    have next : t < b := by omega
    rcases walk.lower t beg next here with ⟨_,⟨step⟩⟩ | early | jump
    · exact ih (t+1) (by omega) (by omega) next (step.belowTop code brick here).1
    · exact (blocked t beg next early).elim
    obtain ⟨l,later,bound,lower⟩ := resume t beg next here jump
    exact ih l (by omega) (by omega) bound lower

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.DriftWalk.near
#print axioms Speedrun.Warps.Skid.DriftWalk.staysLower
