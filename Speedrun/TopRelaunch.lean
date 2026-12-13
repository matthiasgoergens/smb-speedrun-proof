import Speedrun.FasterFour
import Speedrun.TopClear
import Speedrun.JumpFlight

namespace Speedrun.Warps.Skid
open Selector NES World11.Descent World11.Jump

/-- Horizontal travel up to the side check and the projected
collision. Only needed for an attempted crossing of X = 477. -/
def TopStep (rom : ROM) (x exitX : Int) (y : Nat) :=
  477*256 ≤ exitX → ∃ (s u : CPU) (p : Nat),
    256 ≤ coord u.ram ∧ coord u.ram ≤ x+256 ∧
    -40 ≤ signedByte (velocity u.ram).speed ∧
    (signedByte (velocity u.ram).speed < 0 → coord u.ram ≤ x) ∧
    coord u.ram/256 = p ∧ topSide rom (topSetup s p y) (fun d ↦ d == u.ram 0) = true ∧
    check rom (fun m ↦ decide (coord m = exitX)) 36 0xdf4b u = true

theorem TopStep.stays (side : TopCode rom) (wall : ImpedeBlock rom)
    (step : TopStep rom x exitX y) (start : x < 477*256)
    (low : 120 ≤ y) (high : y ≤ 132) : exitX < 477*256 := by
  apply Int.lt_of_not_ge
  intro far
  obtain ⟨s,u,p,margin,cap,speed,back,pixel,probe,out⟩ := step far
  rw [impede_position wall u speed (fun z ↦ decide (z = exitX)),decide_eq_true_eq] at out
  unfold collisionCorrection at out
  have lower : 476 ≤ p := by repeat' split at out <;> omega
  rw [side s p y _ (by omega) (by omega) low high] at probe
  simp [choose] at probe
  rw [← probe] at out
  split at out
  · split at out <;> omega
  · contradiction

/-- From Y = 128, the first thirteen jump updates cannot reach
Y = 112 while descending. Only the first two can remain
at side-probe height. The last update may strike the ceiling. -/
theorem topArc (c : Class) (hold n : Nat) (lo : 1 ≤ hold) (hi : hold ≤ 32)
    (age : n ≤ 13) :
    let r := flight c 128 hold n
    (0 < n → r.y < 112*256 ∨ r.v < 0) ∧
    (120*256 ≤ r.y → n ≤ 2) ∧
    (∀ k ≤ n, r.y ≤ (flight c 128 hold k).y ∨ r.y < 120*256) ∧
    75*256 ≤ r.y ∧ r.y ≤ 128*256 := by
  have checked : ∀ h : Fin 32, ∀ j : Fin 14,
      let r := flight c 128 (h.val+1) j.val
      (0 < j.val → r.y < 112*256 ∨ r.v < 0) ∧
      (120*256 ≤ r.y → j.val ≤ 2) ∧
      (∀ k : Fin 14, k.val ≤ j.val → r.y ≤ (flight c 128 (h.val+1) k.val).y ∨
        r.y < 120*256) ∧ 75*256 ≤ r.y ∧ r.y ≤ 128*256 := by
    cases c <;> decide +kernel
  have ok := checked ⟨hold-1,by omega⟩ ⟨n,by omega⟩
  rw [show (⟨hold-1,by omega⟩ : Fin 32).val+1 = hold by simp; omega] at ok
  exact ⟨ok.1,ok.2.1,fun k le ↦ ok.2.2.1 ⟨k,by omega⟩ le,ok.2.2.2⟩

/-- The final push, projected from the side probes through the
wall handler. For a landing take Y after the height snap. -/
def SideFinish (rom : ROM) (exitX y : Int) :=
  ∃ (s u : CPU) (p : Nat), coord u.ram/256 = p ∧
    topSide rom (topSetup s p (y/256).toNat) (fun d ↦ d == 2) = true ∧
    -40 ≤ signedByte (velocity u.ram).speed ∧ (velocity u.ram).units ≤ 255 ∧
    check rom (fun m ↦ decide (coord m = exitX)) 36 0xdf4b (u.store 0 2) = true

theorem SideFinish.far (side : TopCode rom) (wall : ImpedeBlock rom)
    (push : SideFinish rom exitX y) (lo : 474*256 ≤ exitX)
    (low : 120*256 ≤ y) (high : y ≤ 128*256) : 479*256 ≤ exitX := by
  apply Int.le_of_not_gt
  intro near
  obtain ⟨s,u,p,pos,probe,range,slow,hit⟩ := push
  rw [left_push wall u range slow (fun z _ _ ↦ decide (z = exitX)),decide_eq_true_eq] at hit
  have limit : coord u.ram < 16777216 := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin]
    omega
  rw [side s p _ _ (by omega) (by omega) (by omega) (by omega)] at probe
  simp [choose] at probe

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
    (let last := flight c 128 hold (b-d)
     (d < b → last.y < 120*256 → LastProbe rom (x b) last.y last.v) ∧
     (120*256 ≤ last.y → SideFinish rom (x b) last.y))

theorem TopInterruption.excluded (side : TopCode rom) (wall : ImpedeBlock rom)
    (probe : Background.ProbeCode rom) (clear : TopGeometry rom)
    (floor : BandCode rom) (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (leftImpact : 466*256 ≤ x (a+1)) (rightImpact : x (a+1) < 469*256)
    (trace : TopInterruption rom x a b) : False := by
  have bounds := (schedule candidate opening).2.2 leftImpact rightImpact
  obtain ⟨i,l,d,y,v,g,c,hold,start,gain,land,delay,left,after,fall,ground,lo,hi,air,last⟩ := trace
  have duration := (shortlist candidate opening).1
  have before := fall.release floor (by omega) (by omega) (by omega) left after
  have wait (t : Nat) (low : l ≤ t) (high : t ≤ d) : x t < 477*256 := by
    induction low with
    | refl => exact before
    | @step u h ih =>
      exact (ground u h high).stays side wall (ih (by omega)) (by decide) (by decide)
  have age : b-d ≤ 13 := by omega
  obtain ⟨feet,_,above,bottom,ceiling⟩ := topArc c hold (b-d) lo hi age
  dsimp only at last
  have tile : 120*256 ≤ (flight c 128 hold (b-d)).y := by
    by_cases zero : b-d = 0
    · rw [zero]; change 120*(256 : Int) ≤ 128*256; decide
    apply Int.le_of_not_gt
    intro high
    have := (last.1 (by omega) high).height clear wall probe (by omega) (by omega) bottom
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
  have := (last.2 tile).far side wall (by omega) tile ceiling
  have := jump b delay (by omega)
  omega

theorem Escape.noTopInterruption (code : PairCode rom) (side : TopCode rom) (floor : BandCode rom)
    (clear : TopGeometry rom) (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (witness : Escape rom x a b v f air i) : ¬ TopInterruption rom x a b :=
  fun trace ↦ trace.excluded side code.wall code.probe clear floor candidate opening witness.impact.1 witness.impact.2

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.topArc
#print axioms Speedrun.Warps.Skid.Escape.noTopInterruption
#print axioms Speedrun.Warps.Skid.TopInterruption.excluded
