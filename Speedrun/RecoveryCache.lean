import Speedrun.RecoveryBand
import Speedrun.SkidJump

namespace Speedrun.Warps.Skid.PadMotion
open Selector NES World11.Accel

/-- For an update whose positive speed survives collision, observe
only the packed speed and the saved magnitude. Allow an animation
reset before movement, arbitrary collision masking and any rightward
speed limit with its sign bit clear. -/
def Prior (rom : ROM) (v w : Int) (old saved : Byte) :=
  ∃ (s : CPU) (reg : Byte) (air : Bool) (buttons : Fin 4),
    ((velocity s.ram).units = v ∨ (velocity s.ram).units = 0) ∧
    s.ram 0x700 = old ∧ (s.ram 0x456).toNat < 128 ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    motion rom air s reg (fun m _ ↦ decide
      ((velocity m).units = w ∧ m 0x700 = saved)) = true

theorem Prior.result (code : MotionCode rom) (positive : 256 ≤ w)
    (h : Prior rom v w old saved) :
    saved.toNat = (w/256).natAbs ∨ (w = v ∧ saved = old) := by
  obtain ⟨s,reg,air,buttons,input,rfl,cap,filter,seen⟩ := h
  have travel (t : CPU) :
      moveCheck rom t reg (fun m _ ↦ decide ((velocity m).units = w ∧ m 0x700 = saved)) =
        decide ((velocity t.ram).units = w ∧ t.ram 0x700 = saved) := by
    rw [move_model code.entry code.move]
    unfold finalRAM
    split <;> rfl
  rw [motion_calls code.calls] at seen
  split at seen
  · rename_i coast
    simp only [travel,facing,coast.1,true_or,↓reduceIte,decide_eq_true_eq] at seen
    exact .inr ⟨by omega,seen.2.symm⟩
  have same (j : Nat) (h : j ≠ 0x33) : facing s.ram air j = s.ram j := by
    unfold facing
    split <;> simp [write,h]
  have mask : (s.ram 12 &&& facing s.ram air 0x490).toNat = buttons.val := by
    rw [same _ (by decide)]; exact filter
  have right : (facing s.ram air 0x456).toNat < 128 := by
    rw [same _ (by decide)]; exact cap
  rw [friction_model code.friction _ buttons _ mask right,travel,decide_eq_true_eq] at seen
  obtain ⟨rfl,rfl⟩ := seen
  left
  have correct (m : RAM) (u : Velocity) :
      (saveVelocity m u 0x700).toNat = ((velocity (saveVelocity m u)).units/256).natAbs := by
    change (BitVec.ofNat 8 (signedByte u.speed).natAbs).toNat = (u.units/256).natAbs
    simp only [BitVec.toNat_ofNat,Velocity.units,signedByte]
    split <;> omega
  exact correct _ _

/-- There is no need to trace the cache back to the wall. Even four
moves earlier the speed had to be below the selected threshold. -/
def Recent (rom : ROM) (v : Nat → Int) (j : Nat) (saved : Byte) :=
  ∃ bytes : Nat → Byte, bytes j = saved ∧
    ∀ i, j-4 ≤ i → i < j → v (i+1) = v j →
      Prior rom (v i) (v (i+1)) (bytes i) (bytes (i+1))

theorem Recent.fresh (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (lo : 14 ≤ j) (hi : j < 19) (speed : threshold j ≤ v j)
    (h : Recent rom v j saved) : saved.toNat = (v j/256).natAbs := by
  have table : ∀ k : Fin 19, 14 ≤ k.val →
      335 + 416*((k.val:Int)-4) < threshold k.val ∧ 256 ≤ threshold k.val := by decide
  have splitAt : 335 + 416*((j:Int)-4) < threshold j ∧ 256 ≤ threshold j :=
    table ⟨j,hi⟩ lo
  obtain ⟨bytes,rfl,steps⟩ := h
  have earlier := (r.early (i := j-4) (by omega) (by omega)).1
  have cache (i : Nat) (l : j-4 ≤ i) (u : i ≤ j) (same : v i = v j) :
      (bytes i).toNat = (v j/256).natAbs := by
    induction l with
    | refl => omega
    | @step i l ih =>
      change j-4 ≤ i at l
      rw [Nat.succ_eq_add_one] at same ⊢
      rcases (steps i l u same).result code (by omega) with eq | ⟨vel,keep⟩
      · rw [eq,same]
      rw [keep]
      exact ih (by omega) (vel.symm.trans same)
  exact cache j (by omega) (by omega) rfl

/-- Inputs at the pad split. The previous direction call supplies
$45. No agreement of $0700 with the current speed is assumed. -/
def Raw (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int) (f : Nat → Nat) (j : Nat) :=
  ∃ (s t u r a h dir : CPU) (reg : Byte),
    s.ram 14 ≠ 11 ∧ s.ram 14 ≠ 7 ∧ s.ram 0x74e ≠ 0 ∧
    s.ram 0x704 = 0 ∧ (s.ram 0x1d).toNat ≤ 2 ∧ s.ram 0x70e = 0 ∧
    coord s.ram = x (b+j) ∧ (velocity s.ram).units = v j ∧
    (s.ram 0x33).toNat = f j ∧ Recent rom v j (s.ram 0x700) ∧
    run rom (.call 0xb14c 0xaf93) (fun m ↦ decide
      (m 0x45 = s.ram 0x45 ∧ (m 0x57 = s.ram 0x57 ∨ s.ram 0x57 = 0))) 7 0xb141 dir = true ∧
    play rom s t u r a h reg (fun m _ ↦ decide
      ((m 0x33).toNat = f (j+1) ∧
        ((coord m = x (b+j+1) ∧ (velocity m).units = v (j+1)) ∨
          (x (b+j+1) ≤ x (b+j) ∧ v (j+1) ≤ 255)))) = true

theorem Raw.observed (motion : MotionCode rom) (direction : DirectionBlock rom)
    (trace : Recovery.Trace x b 21 v f) (lo : 14 ≤ j) (hi : j < 19)
    (fast : threshold j ≤ v j) (left : 128*256 ≤ x (b+j))
    (raw : Raw rom x b v f j) :
    Observed rom (x (b+j)) (x (b+j+1)) (v j) (v (j+1)) (f j) (f (j+1)) := by
  obtain ⟨s,t,u,r,a,h,dir,reg,engine,normal,land,dry,state,spring,pos,speed,face,
    cache,turn,seen⟩ := raw
  let frame : Frame := ⟨coord s.ram,velocity s.ram,(s.ram 0x33).toNat,(s.ram 0x45).toNat,
    (s.ram 0x703).toNat,(s.ram 0x783).toNat+1,false⟩
  have range : 256 ≤ (velocity s.ram).units ∧ (velocity s.ram).units ≤ 10495 := by
    have upper := trace.speed (i := j-1) (by omega)
    rw [show j-1+1=j by omega] at upper
    have positive : 256 ≤ threshold j := by unfold threshold; split <;> decide
    unfold Recovery.limit at upper
    omega
  have right := positiveDirection direction dir s turn range.1
  have mag := cache.fresh motion trace lo hi fast
  refine ⟨s,t,u,r,a,h,reg,frame,?_,?_,rfl,speed,face,spring,pos,left,seen⟩
  · refine ⟨⟨?_,rfl,rfl,rfl⟩,engine,normal,land,dry,?_,rfl⟩
    · change (s.ram 0x700).toNat = ((velocity s.ram).units/256).natAbs
      rw [speed,mag]
    intro bad
    rw [bad] at state
    contradiction
  refine ⟨?_,fun _ ↦ congrArg BitVec.toNat right⟩
  change (velocity s.ram).bounded false
  unfold Velocity.units at range
  unfold Velocity.bounded speedLimit
  simp
  omega

#print axioms Raw.observed
#print axioms Recent.fresh
end Speedrun.Warps.Skid.PadMotion
