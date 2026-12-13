import Speedrun.FlightHeat
import Speedrun.FlightSpeed

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel

/-- Below the skid threshold, an increase while staying turned
away from Right excludes a reset and fixes the precise walk gain. -/
theorem Linked.hotGain (code : MotionCode rom) (select : Selector.Selector rom)
    (animation : Animation rom) (h : Linked rom v w face next true warm)
    (lo : 512 ≤ v) (hi : v ≤ 2815) (away : face ≠ 1) (later : next ≠ 1)
    (gain : v < w) : w = v + 416 := by
  obtain ⟨f,i,entry,out,s,reg,buttons,ready,rfl,rfl,hot,e,land,normal,run,table,
    before,faceEq,raw,filter,seen⟩ := h
  have small : f.magnitude < 25 := by unfold Frame.magnitude; omega
  have dir := ready.2 (by omega)
  have size : f.running < 256 := by rw [← e.running]; omega
  have base := (before.result animation small size).1
  rw [selectedTable select entry e land normal run] at table
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [table]
    cases f.mode i <;> simp [physics] <;> decide
  rw [motion_running code i.air s reg buttons filter cap
    (fun _ u d flag ↦ decide (warm = (flag != 0) ∧ d.toNat = next ∧
      (u.units = w ∨ w ≤ 255))),decide_eq_true_eq] at seen
  obtain ⟨rfl,rfl,speed⟩ := seen
  have walk : f.mode i = .walk := by
    unfold Frame.mode
    split
    · simp [show ¬ 25 ≤ f.magnitude by omega]
    split
    · rename_i ground run
      simp [facing,ground,← BitVec.toNat_inj,raw,run.1,dir,write] at later
    rfl
  have turn : f.turn = true := by simp [Frame.turn,dir,away]
  have fast : f.fast = true := by simp [Frame.fast,← hot]
  rw [walk,turn,fast] at table
  rcases speed with eq | slow
  · have upper : (f.base i).units ≤ f.velocity.units := by
      unfold Frame.base
      split
      · exact Int.le_trans (by decide : (⟨0,0⟩ : Velocity).units ≤ 512) lo
      exact Int.le_refl _
    unfold nextSpeed at eq
    split at eq
    · rw [base] at eq
      omega
    rw [base,table] at eq
    have nonneg : 0 ≤ (f.base i).units := by
      unfold Frame.base
      split
      · decide
      omega
    have add := (increasingFriction (f.base i) .walk true true buttons (by decide)
      nonneg (by omega) (by omega)).1
    rw [eq] at add
    change w = (f.base i).units + 416 at add
    unfold Frame.base at add
    split at add
    · change w = 0 + 416 at add
      omega
    exact add
  · omega

open Offsets

def HotCalls (rom : ROM) (v : Nat → Int) (f : Nat → Nat) (hot : Nat → Bool) :=
  ∀ i, 1 ≤ i → i < 14 →
    Linked rom (v i) (v (i+1)) (f i) (f (i+1)) (hot i) (hot (i+1))

def HotFlight (v : Nat → Int) (hot : Nat → Bool) :=
  ∀ i, 1 ≤ i → i ≤ 6 → hot i = true ∧ v (i+1) = v i + 416

theorem hotFlight (code : MotionCode rom) (select : Selector.Selector rom)
    (animation : Animation rom) (r : Recovery.Trace x b 21 v f)
    (calls : Calls rom x b v f air 7) (start : 0 ≤ v 0)
    (candidate : FourTwo.Contender x a b) (urgent : Urgent x a b)
    (linked : HotCalls rom v f hot) : FlightSeven v f air ∧ HotFlight v hot := by
  have links : LinkedCalls rom v f hot := fun i _ hi ↦ linked i (by omega) hi
  obtain ⟨seven,_,six⟩ := flightSeven code r calls start candidate urgent
    (links.trace code select animation)
  refine ⟨seven,?_⟩
  obtain ⟨five,_,_,f6,f7,v7⟩ := seven
  have bounds (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 7) :
      f i ≠ 1 ∧ 416*(i:Int)-120 ≤ v i ∧ v i ≤ 416*(i:Int)+295 ∧ 512 ≤ v i := by
    by_cases small : i ≤ 5
    · have h := five.2.2 (i-1) (by omega)
      rw [show i-1+1=i by omega] at h
      have := five.2.1
      by_cases one : i = 1
      · subst i
        omega
      omega
    have := five.1
    have up6 := (r.early (i:=6) (by decide) (by decide)).2 f6
    have up7 := (r.early (i:=7) (by decide) (by decide)).2 f7
    rcases (show i=6 ∨ i=7 by omega) with rfl|rfl <;> omega
  intro i lo hi
  have on : hot i = true := by
    cases eq : hot i with
    | true => rfl
    | false =>
      have stays (j : Nat) (a : i ≤ j) (z : j ≤ 6) : hot j = false := by
        induction a with
        | refl => exact eq
        | @step j ij ih =>
          have := bounds j (Nat.le_trans lo ij) (by omega)
          exact ((linked j (Nat.le_trans lo ij) (by omega)).step code select animation
            (by omega) (by omega)).keep (ih (by omega))
      exact (stays 6 hi (by decide)).symm.trans six
  have link := linked i lo (by omega)
  rw [on] at link
  have here := bounds i lo (by omega)
  have next := bounds (i+1) (by omega) (by omega)
  exact ⟨on,link.hotGain code select animation here.2.2.2 (by omega) here.1 next.1 (by omega)⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.Linked.hotGain
#print axioms Speedrun.Warps.Skid.hotFlight
