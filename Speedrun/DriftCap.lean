import Speedrun.IndexCap
import Speedrun.AccelBytes
import Speedrun.SkidDrift

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel Offsets

/-- Land movement up to the first background check. The air flag, direction
mask, slot and force are free within their respective ranges. -/
def DriftRaw (rom : ROM) (x : Int) (m : RAM) :=
  ∃ (air : Bool) (s : CPU) (reg : Byte) (buttons : Fin 4),
    coord s.ram = x ∧ 640 ≤ x ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    (velocity s.ram).bounded false ∧ (velocity s.ram).units ≤ 3895 ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    (∀ test : Int → Int → Bool,
      motion rom air s reg (fun r _ ↦ test (coord r) (signedByte (velocity r).speed)) =
        test (coord m) (signedByte (velocity m).speed))

def DriftCall (rom : ROM) (x y : Int) :=
  ∃ (m n : RAM) (es : List Background.Event),
    DriftRaw rom x m ∧ coord n = y ∧
    Background.Path rom 0xdc64 es ∧ BlockWrites.OrdinaryOrCoin es ∧
    Index.Slot m ∧ Index.Execution rom es m n

theorem DriftRaw.bounds (movement : MotionCode rom) (call : DriftRaw rom x m) :
    -40 ≤ signedByte (velocity m).speed ∧ coord m ≤ x+256 ∧
    (signedByte (velocity m).speed ≤ 0 → coord m ≤ x) ∧
    0 ≤ coord m ∧
    (x < 16777216-256 → 896 ≤ x ∨ 0 ≤ signedByte (velocity m).speed → 256 ≤ coord m) := by
  obtain ⟨air,s,reg,buttons,rfl,left,filtered,bounded,slow,
    ⟨p,h,t,land,table⟩,entry⟩ := call
  obtain ⟨right,range⟩ := nextSpeed_bounded air s buttons bounded ⟨p,h,false,t,table⟩
  let w := nextSpeed s.ram air buttons
  have low : -40 ≤ signedByte w.speed := range.1
  have high : signedByte w.speed ≤ 16 := by
    have speed : w.units ≤ 4351 := by
      unfold w nextSpeed
      split
      · omega
      rw [table]
      have := (friction_change _ _ h t buttons land bounded).gain
      have : (physics false p h false t).adder ≤ 456 := by
        cases p <;> cases h <;> cases t <;> decide
      omega
    unfold Velocity.units at speed
    omega
  let pos := ((position s.ram).playerMove w.speed (s.ram 0x70e).toFin).1.position.units
  let test := fun j v => decide (j = pos ∧ v = signedByte w.speed)
  have eq : test (coord m) (signedByte (velocity m).speed) = true := by
    rw [← entry test]
    exact (motion_result movement air s reg buttons filtered right
      (fun r u ↦ test r.position.units (signedByte u.speed))).trans (decide_eq_true ⟨rfl,rfl⟩)
  obtain ⟨atX,atV⟩ := of_decide_eq_true eq
  have travel := ((position s.ram).move_correct w.speed).1
  rw [HorizontalPosition.integrate_units] at travel
  have small : coord s.ram < 16777216 := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units]
    omega
  change _ = (coord s.ram + _) % _ at travel
  rw [atX,atV]
  refine ⟨low,?_⟩
  unfold pos PlayerX.playerMove
  split <;> simp only [coord] at * <;> omega

/-- A positive speed cannot also collect a positive correction.
After a reset even the largest land gain leaves speed below 17. -/
theorem DriftCall.cap (movement : MotionCode rom) (code : Index.Code rom bg hs pcs)
    (call : DriftCall rom x y) : y - x ≤ 256 := by
  obtain ⟨m,n,es,raw,rfl,path,normal,slot,run⟩ := call
  obtain ⟨low,cap,back,zero,margin⟩ := raw.bounds movement
  have left : 640 ≤ x := by
    obtain ⟨_,_,_,_,_,h,_⟩ := raw
    exact h
  obtain ⟨keep,tail⟩ := BlockWrites.contracts code.calls code.blocks code.jump normal
  have effects := (Index.through code path normal slot run).1
  rcases Background.project keep (Background.safe code.background path) tail effects with
    ⟨same,_⟩ | ⟨u,⟨same,spd⟩,exit⟩
  · omega
  have out := exit (fun z ↦ decide (z = coord n))
  rw [impede_position code.wall u (by omega) (fun z ↦ decide (z = coord n)),← same,← spd] at out
  rw [show decide (coord n = coord n) = true from decide_eq_true rfl,decide_eq_true_eq] at out
  have upper : coord n < 16777216 := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units]
    omega
  unfold collisionCorrection at out
  repeat' split at out <;> omega

/-- This test applies at any drift tick, for any impact position. -/
theorem driftDeadline (movement : MotionCode rom) (code : Index.Code rom bg hs pcs)
    (candidate : FourTwo.Contender x a b) (time : j < b)
    (call : DriftCall rom (x j) (x (j+1))) : lost x j ≤ 14096 := by
  have := call.cap movement code
  have := releaseDeadline candidate (j := j+1) time
  unfold lost at *
  omega

/-- Prune an entire prefix without knowing the release tick. Up to
the cutoff, no release could supply the required camera travel.
After it, even one ordinary call breaks the absolute deadline. -/
theorem cutoff (movement : MotionCode rom) (code : Index.Code rom bg hs pcs)
    (early : ∀ i, a+9 ≤ i → i ≤ j → x i + 3280 < 256*(x (a+1)/256 + 21))
    (late : 14096 < lost x j) (call : DriftCall rom (x j) (x (j+1))) :
    ¬ FourTwo.Contender x a b := by
  intro candidate
  by_cases time : j < b
  · have := driftDeadline movement code candidate time call
    omega
  obtain ⟨_,_,len,_,_,_,rise,_,v,f,r,_⟩ := candidate.1
  have := (pairedRecovery r).1
  have := early b (by omega) (by omega)
  omega

/-- A range of prefixes containing the measured first wall. The
impact may be anywhere from pixel 468 onwards. -/
theorem wallBox (movement : MotionCode rom) (code : Index.Code rom bg hs pcs)
    (impact : 468*256 ≤ x 201)
    (eight : x 209 < 121904) (nine : x 210 < 121904)
    (ten : x 211 < 121904) (eleven : x 212 < 121584)
    (call : DriftCall rom (x 212) (x 213)) : ¬ FourTwo.Contender x 200 b := by
  apply cutoff movement code _ _ call
  · intro i lo hi
    change x i + 3280 < 256*(x 201/256 + 21)
    have cases : i = 209 ∨ i = 210 ∨ i = 211 ∨ i = 212 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> omega
  · unfold lost
    omega

theorem exclude212 (movement : MotionCode rom) (code : Index.Code rom bg hs pcs)
    (impact : x 201 = 119920) (eight : x 209 = 121184) (nine : x 210 = 121440)
    (ten : x 211 = 121696) (eleven : x 212 = 121440)
    (call : DriftCall rom (x 212) (x 213)) : ¬ FourTwo.Contender x 200 b := by
  intro candidate
  have := prefix212 candidate impact eight nine ten eleven
  have := call.cap movement code
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.driftDeadline
#print axioms Speedrun.Warps.Skid.exclude212
#print axioms Speedrun.Warps.Skid.cutoff
#print axioms Speedrun.Warps.Skid.wallBox
