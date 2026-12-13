import Speedrun.FasterFour
import Speedrun.TopClear
import Speedrun.JumpFlight

namespace Speedrun.Warps.Skid
open Selector NES World11.Descent World11.Jump

/-- Horizontal travel up to the side check and the projected
collision. Only needed for an attempted crossing of X = 477. -/
def TopStep (rom : ROM) (x exitX : Int) (y : Nat) :=
  x < 477*256 → 477*256 ≤ exitX → ∃ (s u : CPU) (p : Nat) (used : Bool),
    0 ≤ coord u.ram ∧
    (0 ≤ signedByte (velocity u.ram).speed → 256 ≤ coord u.ram) ∧
    coord u.ram ≤ x+256 ∧
    -40 ≤ signedByte (velocity u.ram).speed ∧
    (signedByte (velocity u.ram).speed < 0 → coord u.ram ≤ x) ∧
    coord u.ram/256 = p ∧ topSide rom (topSetup s p y used) (fun d ↦ d == u.ram 0) = true ∧
    check rom (fun m ↦ decide (coord m = exitX)) 36 0xdf4b u = true

/-- Obtain the crossing bounds from the land motion routine.
Only nonnegative speed can select a negative correction, so the
left margin already required by DriftRaw suffices. -/
theorem TopStep.ofMotion (movement : MotionCode rom)
    (trace : x < 477*256 → 477*256 ≤ exitX → ∃ (s u : CPU) (p : Nat) (used : Bool),
      DriftRaw rom x u.ram ∧ coord u.ram/256 = p ∧
      topSide rom (topSetup s p y used) (fun d ↦ d == u.ram 0) = true ∧
      check rom (fun m ↦ decide (coord m = exitX)) 36 0xdf4b u = true) :
    TopStep rom x exitX y := by
  intro near far
  obtain ⟨s,u,p,used,entry,rest⟩ := trace near far
  obtain ⟨low,cap,back,zero,margin⟩ := entry.bounds movement
  exact ⟨s,u,p,used,zero,fun h ↦ margin (by omega) (.inr h),cap,low,
    fun h ↦ back (by omega),rest⟩

theorem TopStep.stays (side : TopCode rom) (wall : ImpedeBlock rom)
    (step : TopStep rom x exitX y) (start : x < 477*256)
    (low : 120 ≤ y) (high : y ≤ 132) : exitX < 477*256 := by
  apply Int.lt_of_not_ge
  intro far
  obtain ⟨s,u,p,used,zero,margin,cap,speed,back,pixel,probe,out⟩ := step start far
  rw [impede_position wall u speed (fun z ↦ decide (z = exitX)),decide_eq_true_eq] at out
  unfold collisionCorrection at out
  have lower : 476 ≤ p := by repeat' split at out <;> omega
  rw [side s p y used _ (by omega) (by omega) low high] at probe
  simp [choose] at probe
  rw [← probe] at out
  split at out
  · split at out <;> omega
  · contradiction

/-- From Y = 128, the first fourteen jump updates cannot reach
Y = 112 while descending. Only the first two can remain
at side-probe height. The last update may strike the ceiling. -/
theorem topArc (c : Class) (hold n : Nat) (lo : 1 ≤ hold) (hi : hold ≤ 32)
    (age : n ≤ 14) :
    let r := flight c 128 hold n
    (0 < n → r.y < 112*256 ∨ r.v < 0) ∧
    (120*256 ≤ r.y → n ≤ 2) ∧
    (∀ k ≤ n, r.y ≤ (flight c 128 hold k).y ∨ r.y < 120*256) ∧
    72*256 ≤ r.y ∧ (r.y = 128*256 ∨ r.y ≤ 124*256) := by
  have checked : ∀ h : Fin 32, ∀ j : Fin 15,
      let r := flight c 128 (h.val+1) j.val
      (0 < j.val → r.y < 112*256 ∨ r.v < 0) ∧
      (120*256 ≤ r.y → j.val ≤ 2) ∧
      (∀ k : Fin 15, k.val ≤ j.val → r.y ≤ (flight c 128 (h.val+1) k.val).y ∨
        r.y < 120*256) ∧ 72*256 ≤ r.y ∧ (r.y = 128*256 ∨ r.y ≤ 124*256) := by
    cases c <;> decide +kernel
  have ok := checked ⟨hold-1,by omega⟩ ⟨n,by omega⟩
  rw [show (⟨hold-1,by omega⟩ : Fin 32).val+1 = hold by simp; omega] at ok
  exact ⟨ok.1,ok.2.1,fun k le ↦ ok.2.2.1 ⟨k,by omega⟩ le,ok.2.2.2⟩

-- The old lower bound of 75 pixels fails one update later.
example : (flight .fast 128 13 14).y = 18488 := by decide +kernel

/-- The final push from a landing or an airborne move. At Y = 128
start after the height snap. In the air start at the head probe
and compare the resulting side to the observed forward selector. -/
def SideFinish (rom : ROM) (exitX y v : Int) :=
  ∃ (s u : CPU) (p : Nat), coord u.ram/256 = p ∧
    (if y = 128*256 then topSide rom (topSetup s p 128) (fun d ↦ d == 2) = true
     else verticalSpeed s.ram = v ∧
       risingSide rom s p (y/256).toNat (fun d ↦ d != 2) = false) ∧
    -40 ≤ signedByte (velocity u.ram).speed ∧ (velocity u.ram).units ≤ 255 ∧
    check rom (fun m ↦ decide (coord m = exitX)) 36 0xdf4b (u.store 0 2) = true

theorem SideFinish.far (side : TopCode rom) (wall : ImpedeBlock rom)
    (rise : RisingCode rom) (push : SideFinish rom exitX y v) (lo : 474*256 ≤ exitX)
    (low : 120*256 ≤ y) (high : y = 128*256 ∨ y ≤ 124*256)
    (up : y ≠ 128*256 → v < 0) : 479*256 ≤ exitX := by
  apply Int.le_of_not_gt
  intro near
  obtain ⟨s,u,p,pos,probe,range,slow,hit⟩ := push
  rw [left_push wall u range slow (fun z _ _ ↦ decide (z = exitX)),decide_eq_true_eq] at hit
  have limit : coord u.ram < 16777216 := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin]
    omega
  split at probe
  · rw [side s p _ false _ (by omega) (by omega) (by decide) (by decide)] at probe
    simp [choose] at probe
  · rename_i airborne
    obtain ⟨speed,path⟩ := probe
    have neg := up airborne
    have sign : ∀ b : Byte, signedByte b.toFin < 0 → b.msb = true := by decide +kernel
    unfold verticalSpeed at speed
    have rising := sign (s.ram 0x9f) (by omega)
    rw [rise s p _ _ (by omega) (by omega) (by omega) (by omega)] at path
    simp [choose,rising] at path

/-- Once a top landing is still left of 477, neither waiting nor an
ordinary relaunch can reach that pixel on a final forward correction. -/
theorem stayAfterLanding {x : Nat → Int} {l b d : Nat} (side : TopCode rom) (wall : ImpedeBlock rom)
    (probe : Background.ProbeCode rom) (clear : TopGeometry rom)
    (before : x l < 477*256) (delay : d ≤ b) (land : l ≤ d)
    (age : b-d ≤ 14) (lo : 1 ≤ hold) (hi : hold ≤ 32)
    (low : 474*256 ≤ x b) (high : x b < 484*256)
    (ground : ∀ t, l ≤ t → t < d → TopStep rom (x t) (x (t+1)) 128)
    (air : ∀ t, d ≤ t → t < b →
      let z := (flight c 128 hold (t+1-d)).y
      120*256 ≤ z → TopStep rom (x t) (x (t+1)) (z/256).toNat)
    (last : d < b → (flight c 128 hold (b-d)).y < 120*256 →
      LastProbe rom (x b) (flight c 128 hold (b-d)).y (flight c 128 hold (b-d)).v) :
    x b < 477*256 ∧ 120*256 ≤ (flight c 128 hold (b-d)).y := by
  have wait (t : Nat) (low : l ≤ t) (high : t ≤ d) : x t < 477*256 := by
    induction low with
    | refl => exact before
    | @step u h ih =>
      exact (ground u h high).stays side wall (ih (by omega)) (by decide) (by decide)
  obtain ⟨feet,_,above,bottom,ceiling⟩ := topArc c hold (b-d) lo hi age
  have tile : 120*256 ≤ (flight c 128 hold (b-d)).y := by
    by_cases zero : b-d = 0
    · rw [zero]; change 120*(256 : Int) ≤ 128*256; decide
    apply Int.le_of_not_gt
    intro high
    have := (last (by omega) high).height clear wall probe (by omega) (by omega) bottom
      (fun h ↦ (feet (by omega)).resolve_left (by omega))
    omega
  have jump (t : Nat) (low : d ≤ t) (high : t ≤ b) : x t < 477*256 := by
    induction low with
    | refl => exact wait d (by omega) (by omega)
    | @step u h ih =>
      change d ≤ u at h
      have := above (u+1-d) (by omega)
      have top := (topArc c hold (u+1-d) lo hi (by omega)).2.2.2.2
      exact (air u h high (by omega)).stays side wall (ih (by omega)) (by omega) (by omega)
  exact ⟨jump b delay (by omega),tile⟩

/-- Land at the top, optionally wait, then take a single ordinary
jump. Index l is before the landing update and d before takeoff.
Trace a final airborne push from foot entry, and a final push
at the top surface from side entry. -/
def TopInterruption (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ i l d y v g c hold,
    a+1 ≤ i ∧ i < l ∧ l < d ∧ d ≤ b ∧ x i < 469*256 ∧
    (∀ t, i < t → t ≤ l → 469*256 ≤ x t) ∧
    TerminalFall rom x y v i l g ∧
    (∀ t, l ≤ t → t < d → TopStep rom (x t) (x (t+1)) 128) ∧
    1 ≤ hold ∧ hold ≤ 32 ∧
    (∀ t, d ≤ t → t < b →
      let z := (flight c 128 hold (t+1-d)).y
      120*256 ≤ z → TopStep rom (x t) (x (t+1)) (z/256).toNat) ∧
    (let last : Flight := flight c 128 hold (b-d)
     (d < b → last.y < 120*256 → LastProbe rom (x b) last.y last.v) ∧
     (120*256 ≤ last.y → SideFinish rom (x b) last.y last.v))

theorem TopInterruption.excluded (side : TopCode rom) (wall : ImpedeBlock rom)
    (probe : Background.ProbeCode rom) (clear : TopGeometry rom)
    (floor : BandCode rom) (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (leftImpact : 466*256 ≤ x (a+1)) (rightImpact : x (a+1) < 469*256)
    (trace : TopInterruption rom x a b) : False := by
  have bounds := (schedule candidate opening).2.2 leftImpact rightImpact
  obtain ⟨i,l,d,y,v,g,c,hold,start,gain,land,delay,left,after,fall,ground,lo,hi,air,last⟩ := trace
  have duration := (shortlist candidate opening).1
  have before := fall.release floor (by omega) (by omega) (by omega) left after
  have age : b-d ≤ 14 := by omega
  dsimp only at last
  obtain ⟨near,tile⟩ := stayAfterLanding side wall probe clear before delay (by omega : l ≤ d)
    age lo hi (by omega) (by omega) ground air last.1
  obtain ⟨feet,_,_,_,ceiling⟩ := topArc c hold (b-d) lo hi age
  have far := (last.2 tile).far side wall clear.rise (by omega) tile ceiling (by
    intro h
    by_cases zero : b-d = 0
    · rw [zero] at h
      exact (h rfl).elim
    exact (feet (by omega)).resolve_left (by omega))
  omega

theorem Escape.noTopInterruption (code : PairCode rom) (side : TopCode rom) (floor : BandCode rom)
    (clear : TopGeometry rom) (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (witness : Escape rom x a b v f air i) : ¬ TopInterruption rom x a b :=
  fun trace ↦ trace.excluded side code.wall code.probe clear floor candidate opening witness.impact.1 witness.impact.2

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.TopStep.ofMotion
#print axioms Speedrun.Warps.Skid.topArc
#print axioms Speedrun.Warps.Skid.Escape.noTopInterruption
#print axioms Speedrun.Warps.Skid.TopInterruption.excluded
