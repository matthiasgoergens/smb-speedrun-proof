import Speedrun.WallSchedule

namespace Speedrun.Warps.Skid
open Selector NES

/-- Position projection for a drift call. Give the caller either a
direct exit or the position returned by the wall handler. -/
def DriftPosition (rom : ROM) (x y v : Int) (air : Bool) (raw : Byte) :=
  ∃ (s : CPU) (reg : Byte) (m : RAM),
    coord s.ram = x ∧ (velocity s.ram).units = v ∧ s.ram 12 = raw ∧
    (∀ post : RAM → Bool, motion rom air s reg (fun r _ ↦ post r) = post m) ∧
    (coord m = y ∨ ∃ t : CPU, coord t.ram = coord m ∧ velocity t.ram = velocity m ∧
      check rom (fun n ↦ decide (coord n = y)) 36 0xdf4b t = true)

theorem DriftPosition.coast (code : MotionCode rom) (wall : ImpedeBlock rom)
    (call : DriftPosition rom x y v true 0) (lo : 0 ≤ v) (hi : v ≤ 255) :
    y = x ∨ y = (x-256)%16777216 ∨ y = (x+256)%16777216 := by
  obtain ⟨s,reg,m,rfl,rfl,zero,run,exit⟩ := call
  have stopped : signedByte (velocity s.ram).speed = 0 := by
    unfold Velocity.units at lo hi
    omega
  have travel : coord m = coord s.ram ∧ signedByte (velocity m).speed = 0 := by
    let test := fun r : RAM ↦ decide (coord r = coord s.ram ∧ signedByte (velocity r).speed = 0)
    have h := run test
    rw [motion_calls code.calls] at h
    simp only [zero,true_and,↓reduceIte,facing,true_or] at h
    rw [move_model code.entry code.move] at h
    apply of_decide_eq_true
    change test m = true
    rw [← h]
    unfold test finalRAM
    rw [decide_eq_true_eq]
    split
    · rename_i spring
      refine ⟨?_,stopped⟩
      change s.ram 0x70e = 0 at spring
      simp only [PlayerX.playerMove,spring,show (0 : Byte).toFin = 0 by rfl,↓reduceIte]
      have eq := ((position s.ram).move_correct (velocity s.ram).speed).1
      rw [HorizontalPosition.integrate_units,stopped] at eq
      have bound : (position s.ram).position.units < 16777216 ∧
          0 ≤ (position s.ram).position.units := by
        simp only [position,PlayerX.position,HorizontalPosition.units]
        omega
      change ((position s.ram).move (velocity s.ram).speed).1.position.units =
        (position s.ram).position.units
      omega
    exact ⟨rfl,stopped⟩
  rcases exit with direct | ⟨t,pos,vel,seen⟩
  · exact .inl (direct.symm.trans travel.1)
  have speed : signedByte (velocity t.ram).speed = 0 := by rw [vel,travel.2]
  rw [impede_position wall t (by omega) (fun j ↦ decide (j = y)),decide_eq_true_eq,
    speed,pos,travel.1] at seen
  unfold collisionCorrection at seen
  split at seen <;> simp at seen <;> omega

/-- Each required column must have a rightward push, even if some
moves are idle or backwards. Work in unwrapped coordinates. -/
private theorem visit (p : Nat → Int)
    (moves : ∀ i < 12, p (i+1) = p i ∨ p (i+1) = p i - 256 ∨ p (i+1) = p i + 256)
    (gain : 2032 ≤ p 12 - p 0 ∧ p 12 - p 0 ≤ 2048) :
    p 12 = p 0 + 2048 ∧ ∀ j : Nat, j < 8 →
      ∃ i < 12, i ≤ j+4 ∧ p i = p 0 + 256*(j : Int) ∧ p (i+1) = p i + 256 := by
  have grid (i : Nat) (hi : i ≤ 12) : (p i - p 0)%256 = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have := moves i (by omega)
      omega
  have := grid 12 (by decide)
  refine ⟨by omega,?_⟩
  intro j hj
  apply Classical.byContradiction
  intro absent
  have cap (i : Nat) (hi : i ≤ j+5) : p i ≤ p 0 + 256*(j : Int) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := grid i (by omega)
      have := moves i (by omega)
      have notBoth : ¬(p i = p 0 + 256*(j : Int) ∧ p (i+1) = p i + 256) :=
        fun h ↦ absent ⟨i,by omega,by omega,h⟩
      omega
  have late (i : Nat) (hi : i ≤ 12) (l : j+5 ≤ i) :
      p i ≤ p (j+5) + 256*((i : Int)-j-5) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases e : i+1 = j+5
      · rw [e]
        omega
      have := ih (by omega) (by omega)
      have := moves i hi
      omega
  have := cap (j+5) (by omega)
  have := late 12 (by decide) (by omega)
  omega

/-- Every one of eight consecutive pixel positions must admit a
push to the right. The order and number of other contacts are free. -/
theorem coastColumns (code : MotionCode rom) (wall : ImpedeBlock rom)
    (schedule : FourSlip x a b) (start : 50 ≤ a) (finish : b ≤ 549)
    (fast : HighRecovery rom v f air)
    (u : Nat → Int) (saved : Nat → Byte) (fly : Nat → Bool) (raw : Nat → Byte)
    (initial : 0 ≤ u 0 ∧ u 0 ≤ 255) (eq : u 12 = v 0)
    (moves : ∀ i < 12, DriftMotion rom (u i) (u (i+1)) (saved i) (saved (i+1)) (fly i) (raw i))
    (pos : ∀ i < 12, DriftPosition rom (x (a+1+i)) (x (a+1+i+1)) (u i) (fly i) (raw i))
    (release : AirSelection rom (saved 12) (v 1)) :
    slip x a b = 1024 ∧ ∀ j : Nat, j < 8 → ∃ i < 12, i ≤ j+4 ∧
      x (a+1+i) = x (a+1) + 256*(j : Int) ∧ x (a+1+i+1) = x (a+1+i) + 256 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,link⟩ := fast
  obtain ⟨_,_,same,coast⟩ := link u saved fly raw initial eq moves release
  let p := fun i ↦ x (a+1+i)
  have clock := schedule.clock
  have pixel := schedule.pixel
  have step (i : Nat) (hi : i < 12) :
      p (i+1) = p i ∨ p (i+1) = (p i-256)%16777216 ∨ p (i+1) = (p i+256)%16777216 := by
    obtain ⟨flying,zero,_⟩ := coast i hi
    have h := pos i hi
    rw [flying,zero,same i (by omega)] at h
    exact h.coast code wall initial.1 initial.2
  have bound (i : Nat) (hi : i ≤ 12) :
      256*(13-(i : Int)) ≤ p i ∧ p i ≤ 400000 + 256*(i : Int) := by
    induction i with
    | zero =>
      change 256*(13-(0 : Int)) ≤ x (a+1) ∧ x (a+1) ≤ 400000 + 256*(0 : Int)
      omega
    | succ i ih =>
      have := ih (by omega)
      have := step i hi
      omega
  have moves' (i : Nat) (hi : i < 12) :
      p (i+1) = p i ∨ p (i+1) = p i-256 ∨ p (i+1) = p i+256 := by
    have := bound i (by omega)
    have := step i hi
    omega
  have endpt : p 12 = x b := by unfold p; rw [show a+1+12=b by omega]
  have gain := schedule.gain
  have first : p 0 = x (a+1) := rfl
  obtain ⟨travel,columns⟩ := visit p moves' (by omega)
  exact ⟨by unfold slip; omega,columns⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.coastColumns
