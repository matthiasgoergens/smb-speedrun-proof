import Speedrun.WallAscent
import Speedrun.DriftChain

namespace Speedrun.Warps.Skid
open Selector NES

def EntryClear (rom : ROM) :=
  ∀ x : Int, x/256 = 469 → EmptyApproach rom x

/-- The left edge of column 30 is clear above the brick. -/
def HighSideCode (rom : ROM) :=
  ∀ s p y, 478 ≤ p → p ≤ 482 → 72 ≤ y → y ≤ 119 →
    leftPass rom (clearSetup s p y) (fun m ↦ m 0 == 1) = true

def HighSide (rom : ROM) (x : Int) (y : Nat) :=
  HighSideCode rom ∧ 72 ≤ y ∧ ∃ raw s, raw < x ∧
    SidePass rom raw x (clearSetup s (raw/256).toNat y)

theorem HighSide.blocked (code : PairCode rom) (loop : Side.Code rom)
    (path : HighSide rom x y) (lo : 479*256 ≤ x) (hi : x < 484*256)
    (top : y ≤ 119) : False := by
  obtain ⟨check,bottom,raw,s,advance,pass⟩ := path
  obtain ⟨pos,bad⟩ := pass.left code.wall loop advance
  rw [check s _ _ (by omega) (by omega) bottom top] at bad
  contradiction

/-- Ordinary movement above the bricks. A grounded frame at 112
can wait or jump. The first descending move into 113–116 takes
the landing path. No restriction on upward acceleration. -/
def AboveStep (rom : ROM) (y w : Nat) :=
  ∃ z speed frac, 5 ≤ y ∧ HeightSpeed speed frac ∧
    VerticalMove rom y z speed frac ∧ (y = 112 → speed ≤ 0) ∧
    ((z ≤ 112 ∧ w = z) ∨ ∃ mode, Snapped rom z w mode)

theorem AboveStep.stays (code : PairCode rom) (step : AboveStep rom y w) (high : y ≤ 112) :
    w ≤ 112 := by
  obtain ⟨z,v,f,lo,speed,move,ground,same|⟨mode,land⟩⟩ := step
  · omega
  have bound := move.pageBounds code.gravity lo (by omega) speed
  have := (land.result code.snap).2.1
  by_cases edge : y = 112
  · have := bound.2.2.2 (ground edge)
    omega
  omega

def AboveWalk (rom : ROM) (u : Nat → LowerState) (r b : Nat) (y v : Nat → Int) :=
  ∀ t, r ≤ t → t < b → Above (u t) (y t) (v t) →
    (if (u t).y ≤ 112 then AboveStep rom (u t).y (u (t+1)).y
     else RisingUpdate rom (y t) (v t) (y (t+1)) (v (t+1)) (u (t+1)))

theorem AboveWalk.stays (code : PairCode rom) (gravity : PlayerGravity rom)
    (path : AboveWalk rom u r b y v) (time : r ≤ b) (entry : Above (u r) (y r) (v r)) :
    Above (u b) (y b) (v b) := by
  have bound (t : Nat) (lo : r ≤ t) (hi : t ≤ b) : Above (u t) (y t) (v t) := by
    induction lo with
    | refl => exact entry
    | @step t h ih =>
      have prev := ih (by omega)
      have next := path t h hi prev
      split at next
      · exact .inl (next.stays code (by assumption))
      exact prev.rise gravity (by omega) next
  exact bound b time (by omega)

/-- The last approach to 469 can have arbitrary earlier reversals.
At the crossing, project the actual correction, ordinary contact
or vertical state. The lower alternative also admits a coin pickup. -/
def Enter469 (rom : ROM) (start stop : Int) (u : LowerState) (y v : Int) :=
  (EntryClear rom ∧ ReleaseCode rom ∧ ∃ speed, ReleaseFoot rom stop speed u) ∨
  (FeetAt rom 469 ∧ OrdinaryEntry rom start stop) ∨
  (∃ raw s h, raw < stop ∧ 72 ≤ h ∧ h < 184 ∧
    SidePass rom raw stop (sideColumn s (raw/256).toNat h)) ∨
  Above u y v ∨ u.belowTop ∨ (∃ y, 128 ≤ y ∧ y ≤ 180 ∧ Snapped rom y u.y u.mode)

theorem Enter469.classify (code : PairCode rom) (gate : FootGate rom)
    (loop : Side.Code rom) (column : ColumnCode rom)
    (entry : Enter469 rom start stop u y v) (gain : start < stop) (pixel : stop/256 = 469) :
    Above u y v ∨ u.onTop ∨ u.topFall ∨ u.belowTop := by
  rcases entry with ⟨empty,checks,speed,foot⟩ | ⟨feet,ordinary⟩ |
    ⟨raw,s,h,advance,lo,hi,path⟩ | high | lower | ⟨y,lo,hi,snap⟩
  · obtain ⟨band,mode,down,_⟩ := foot.atPixel code checks gate (empty stop pixel) (by omega)
    unfold FootBand at band
    right; right
    by_cases top : u.y < 128
    · exact .inl ⟨mode,by omega,by omega,down⟩
    exact .inr (.inr ⟨mode,by omega,by omega,down⟩)
  · have := ordinary.stopped code feet pixel
    omega
  · obtain ⟨pos,fail⟩ := path.left code.wall loop advance
    rw [column s _ h (by omega) (by omega) lo hi] at fail
    contradiction
  · exact .inl high
  · exact .inr (.inr (.inr lower))
  obtain ⟨_,base,mode⟩ := snap.result code.snap
  by_cases top : u.y = 128
  · exact .inr (.inl ⟨top,mode⟩)
  exact .inr (.inr (.inr (.inl ⟨mode,by omega⟩)))

/-- A lower entry can use ordinary updates and jumps with a reset.
No single-move drift cap is needed. The outside progress check is
requested only on the reset branch. -/
def ResetWalk (rom : ROM) (x : Nat → Int) (a i b : Nat) (last : LowerState) :=
  ∃ u : Nat → LowerState, u b = last ∧ (u (i+1)).belowTop ∧
    GroundSteps rom x u (i+1) b ∧
    ∀ t, i < t → t < b → (u t).belowTop →
      (∃ air, Nonempty (LowerUpdate rom (u t) (u (t+1)) air)) ∨
      (CornerReset rom x u t b ∧ (OuterProgress x u i t b ∨ DriftChain rom x a b))

theorem ResetWalk.lower (code : PairCode rom) (side : TopCode rom)
    (brick : LowerHeadCode rom) (gate : FootGate rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (clear : TopGeometry rom) (gravity : PlayerGravity rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (leftImpact : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (low : 477*256 ≤ x b) (high : x b < 484*256)
    (lo : a+1 ≤ i) (time : i < b) (left : x i < 469*256)
    (after : ∀ t, i < t → t ≤ b → 469*256 ≤ x t)
    (path : ResetWalk rom x a i b last) : last.belowTop := by
  obtain ⟨u,rfl,initial,ground,move⟩ := path
  have duration := (shortlist candidate opening).1
  suffices ∀ n d, b-d ≤ n → i < d → d ≤ b → (u d).belowTop → (u b).belowTop from
    this b (i+1) (by omega) (by omega) time initial
  intro n
  induction n with
  | zero =>
    intro d len beg finish here
    rwa [show b = d by omega]
  | succ n ih =>
    intro d len beg finish here
    by_cases eq : d = b
    · exact eq ▸ here
    have h : d < b := by omega
    rcases move d beg h here with ⟨_,⟨step⟩⟩ | ⟨jump,outside⟩
    · exact ih (d+1) (by omega) (by omega) h (step.belowTop code brick here).1
    have progress : OuterProgress x u i d b := by
      rcases outside with direct | chain
      · exact direct
      have limit := chain.cap code.movement code.wall candidate opening leftImpact right low
      exact .ofCap (by omega) (fun t l h ↦ limit t (by omega) h)
    obtain ⟨j,later,bound,_,resume⟩ :=
      jump.aggregate code gravity brick loop column gate candidate opening leftImpact right low
        lo left (by omega) h (fun t a c ↦ after t (by omega) c) progress here
    rcases resume with lower | ⟨near,top⟩
    · exact ih j (by omega) (by omega) bound lower
    exact (ground.near code side clear (by omega : i+1 ≤ j) bound
      (by omega) top near low high).elim

/-- Evidence before the last crossing is irrelevant. Both regions
use the same sequence of observed states until release. -/
def LocalDrift (rom : ROM) (x : Nat → Int) (a b : Nat) (last : LowerState) :=
  ∀ i, a+1 ≤ i → i < b → x i < 469*256 →
    (∀ t, i < t → t ≤ b → 469*256 ≤ x t) →
    ResetWalk rom x a i b last ∨
    (DriftChain rom x a b ∨ ∀ t, i ≤ t → t < b → x (t+1)-x t ≤ 256) ∧
    ∃ (u : Nat → LowerState), ∃ y v g,
      u b = last ∧ Enter469 rom (x i) (x (i+1)) (u (i+1)) (y (i+1)) (v (i+1)) ∧
      DriftWalk rom x u (i+1) b y v g ∧ AboveWalk rom u (i+1) b y v

theorem LocalDrift.region (code : PairCode rom) (side : TopCode rom)
    (brick : LowerHeadCode rom) (gate : FootGate rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (clear : TopGeometry rom) (gravity : PlayerGravity rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (leftImpact : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (low : 477*256 ≤ x b) (high : x b < 484*256)
    (path : LocalDrift rom x a b last) :
    (last.y ≤ 119 ∧ (113 ≤ last.y → last.vy.msb = true)) ∨ last.belowTop := by
  have len := candidate.1.2.2.1
  have cap := (shortlist candidate opening).1
  obtain ⟨i,lo,hi,left,after⟩ := lastBelow (b := b) (by omega) right
  have time : i < b := by
    by_cases eq : i = b
    · subst i; omega
    omega
  rcases path i lo time left after with reset | ⟨gain,u,y,v,g,rfl,entry,walk,above⟩
  · exact .inr (reset.lower code side brick gate loop column clear gravity candidate opening
      leftImpact right low high lo time left after)
  have stepCap (t : Nat) (beg : i ≤ t) (endTime : t < b) : x (t+1)-x t ≤ 256 := by
    rcases gain with chain | direct
    · exact chain.cap code.movement code.wall candidate opening leftImpact right low
        t (by omega) endTime
    exact direct t beg endTime
  have := after (i+1) (by omega) (by omega)
  have := stepCap i (by omega) time
  rcases entry.classify code gate loop column (by omega) (by omega) with top | ground | fall | lower
  · left
    rcases above.stays code gravity time top with small | ⟨height,up,_⟩
    · exact ⟨by omega,by intro; omega⟩
    exact ⟨height,fun _ ↦ up⟩
  · exact (walk.ground.near code side clear (Nat.le_refl _) time (by omega)
      ground (by omega) low high).elim
  · exact (walk.near code side clear (fun t l h ↦ stepCap t (by omega) h)
      fall (by omega) time (by omega) low high).elim
  right
  apply walk.staysLower code brick lower time
  · intro d l h jump
    exact jump.excluded code loop column gate candidate opening leftImpact right low
      lo left (by omega) h (fun t a c ↦ after t (by omega) c) stepCap
  intro d l h initial jump
  have back : BackBefore x u d b := by
    rcases jump with slow | flight | reset
    · obtain ⟨j,later,finish,duration,near,resume⟩ :=
        slow.returns code brick loop column candidate opening leftImpact right low
          lo left (by omega) h (fun t a c ↦ after t (by omega) c) stepCap initial
      exact ⟨j,later,finish,by omega,resume.imp_right (fun g ↦ ⟨near,g⟩)⟩
    · obtain ⟨j,later,finish,duration,near,resume⟩ :=
        flight.returns code gravity brick loop column candidate opening leftImpact right low
          lo left (by omega) h (fun t a c ↦ after t (by omega) c) stepCap initial
      exact ⟨j,later,finish,by omega,resume.imp_right (fun g ↦ ⟨near,g⟩)⟩
    exact reset.returns code gravity brick loop column gate candidate opening leftImpact right low
        lo left (by omega) h (fun t a c ↦ after t (by omega) c) stepCap initial
  obtain ⟨j,later,finish,_,resume⟩ := back
  rcases resume with lower | ⟨near,ground⟩
  · exact ⟨j,later,finish,lower⟩
  exact (walk.ground.near code side clear (by omega : i+1 ≤ j) finish
    (by omega) ground near low high).elim

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.LocalDrift.region
#print axioms Speedrun.Warps.Skid.HighSide.blocked
#print axioms Speedrun.Warps.Skid.ResetWalk.lower
