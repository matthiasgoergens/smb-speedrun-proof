import Speedrun.StaleRelease

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel

/-- The movement output can pass through a wall correction or be
carried to the next call unchanged. Only three bytes are linked. -/
def DriftExit (rom : ROM) (m : RAM) (w : Int) (saved : Byte) :=
  let post := fun n : RAM ↦ decide ((velocity n).units = w ∧ n 0x700 = saved)
  post m = true ∨ ∃ s : CPU, velocity s.ram = velocity m ∧ s.ram 0x700 = m 0x700 ∧
    check rom post 36 0xdf4b s = true

theorem DriftExit.result (wall : ImpedeBlock rom) (h : DriftExit rom m w saved) :
    saved = m 0x700 ∧ (w = (velocity m).units ∨ w = (velocity m).units % 256) := by
  unfold DriftExit at h
  dsimp only at h
  rcases h with direct | ⟨s,vel,mag,run⟩
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true direct
    exact ⟨rfl,.inl rfl⟩
  rw [← vel,← mag]
  have keep (n : RAM) (b : Byte) : velocity (blockSide n b) = velocity n := rfl
  have same (n : RAM) (b : Byte) : blockSide n b 0x700 = n 0x700 := rfl
  have reset (a b : Byte) :
      (velocity (push s.ram a b)).units = (velocity s.ram).units % 256 := by
    change (0 : Int) + (s.ram 0x705).toNat = _
    simp only [velocity,Velocity.units,BitVec.val_toFin]
    omega
  have savedPush (a b : Byte) : push s.ram a b 0x700 = s.ram 0x700 := rfl
  rw [wall] at run
  simp only [choose,keep,same,reset,savedPush] at run
  repeat' split at run
  all_goals obtain ⟨speed,eq⟩ := of_decide_eq_true run
  all_goals first | exact ⟨eq.symm,.inl speed.symm⟩ | exact ⟨eq.symm,.inr speed.symm⟩

def DriftMotion (rom : ROM) (v w : Int) (before after : Byte) (air : Bool) (raw : Byte) :=
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4) (m : RAM),
    ((velocity s.ram).units = v ∨ (air = false ∧ (velocity s.ram).units = 0)) ∧
    s.ram 0x700 = before ∧ s.ram 12 = raw ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    (∀ post : RAM → Bool, motion rom air s reg (fun r _ ↦ post r) = post m) ∧
    DriftExit rom m w after

private def rangeAt (i : Nat) (v : Int) :=
  -456*(i : Int) ≤ v ∧ v ≤ 255 + 456*(i : Int)

private theorem driftStep (code : MotionCode rom) (wall : ImpedeBlock rom)
    (h : DriftMotion rom v w before after air raw) (time : i < 13) (bound : rangeAt i v) :
    rangeAt (i+1) w ∧ SlowMove rom before after air raw ∧
      (air = true → raw = 0 → 0 ≤ v → v ≤ 255 → w = v) := by
  obtain ⟨s,reg,buttons,m,entry,rfl,rfl,filter,⟨p,h,t,land,table⟩,run,exit⟩ := h
  obtain ⟨rfl,out⟩ := exit.result wall
  unfold rangeAt at *
  have incoming : rangeAt i (velocity s.ram).units := by unfold rangeAt; omega
  unfold rangeAt at incoming
  have bounded : (velocity s.ram).bounded false := by
    unfold Velocity.units at incoming
    unfold Velocity.bounded speedLimit
    simp
    omega
  have cap := (nextSpeed_bounded air s buttons bounded ⟨p,h,false,t,table⟩).1
  have eq : (velocity m).units = (nextSpeed s.ram air buttons).units := by
    let test := fun u : Velocity ↦ decide (u.units = (nextSpeed s.ram air buttons).units)
    have seen := run (fun r ↦ test (velocity r))
    rw [motion_result code air s reg buttons filter cap (fun _ u ↦ test u)] at seen
    exact of_decide_eq_true (seen.symm.trans (decide_eq_true rfl))
  have next : -456*((i+1 : Nat) : Int) ≤ (velocity m).units ∧
      (velocity m).units ≤ 255 + 456*((i+1 : Nat) : Int) := by
    rw [eq]
    unfold nextSpeed
    split
    · omega
    rw [table]
    have change := friction_change _ _ h t buttons land bounded
    have := change.gain
    have := change.loss
    have : (physics false p h false t).adder ≤ 456 := by
      cases p <;> cases h <;> cases t <;> decide
    omega
  refine ⟨by omega,⟨s,reg,buttons,rfl,rfl,filter,cap,?_⟩,?_⟩
  · rw [run (fun r ↦ decide (r 0x700 = m 0x700 ∧ magnitude (r 0x57) < 25)),decide_eq_true_eq]
    refine ⟨rfl,?_⟩
    simp only [Velocity.units,velocity] at next
    simp only [magnitude,BitVec.lt_def,BitVec.toNat_ofNat]
    change (signedByte (m 0x57).toFin).natAbs % 256 < 25
    omega
  intro fly zero lo hi
  simp [nextSpeed,fly,zero] at eq
  simp [fly] at entry
  omega

/-- Two land calls from a cleared speed byte. The first may itself
end in a correction. The second may stop before its correction. -/
theorem twoMoves (code : MotionCode rom) (wall : ImpedeBlock rom)
    (start : 0 ≤ v ∧ v ≤ 255)
    (first : DriftMotion rom v w a b air raw)
    (second : DriftMotion rom w z c d fly pad) : -912 ≤ z ∧ z ≤ 1167 := by
  have one := (driftStep code wall first (i := 0) (by decide) start).1
  exact (driftStep code wall second (i := 1) (by decide) one).1

/-- A wall impact leaves a zero speed byte. Even with maximally
generous dry-land tables, thirteen updates cannot restore a saved
magnitude of 25. A fast release therefore forces coasting throughout. -/
theorem driftForce (code : MotionCode rom) (wall : ImpedeBlock rom)
    (select : Selector.Selector rom) (v : Nat → Int) (saved : Nat → Byte)
    (air : Nat → Bool) (raw : Nat → Byte)
    (len : n ≤ 13) (start : 0 ≤ v 0 ∧ v 0 ≤ 255)
    (moves : ∀ i < n, DriftMotion rom (v i) (v (i+1)) (saved i) (saved (i+1)) (air i) (raw i))
    (release : AirSelection rom (saved n) w) (fast : 672 ≤ w) :
    (∀ i ≤ n, v i = v 0) ∧ (∀ i < n, air i = true ∧ raw i = 0 ∧ saved i = saved n) := by
  have bound (i : Nat) (hi : i ≤ n) : rangeAt i (v i) := by
    induction i with
    | zero => simpa [rangeAt] using start
    | succ i ih => exact (driftStep code wall (moves i hi) (by omega) (ih (by omega))).1
  have step (i : Nat) (hi : i < n) :=
    (driftStep code wall (moves i hi) (by omega) (bound i (by omega))).2
  have coast := staleRun code select saved air raw (fun i hi ↦ (step i hi).1) release fast
  refine ⟨?_,coast⟩
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have prev := ih (by omega)
    obtain ⟨fly,zero,_⟩ := coast i hi
    exact ((step i hi).2 fly zero (by omega) (by omega)).trans prev

/-- Optional observations for the thirteen calls after impact at 199.
Link the release force to the recovery trace and $0700 to the selector. -/
def ImpactRestriction (rom : ROM) (force first : Int) :=
  ∀ (v : Nat → Int) (saved : Nat → Byte) (air : Nat → Bool) (raw : Nat → Byte),
    0 ≤ v 0 ∧ v 0 ≤ 255 → v 13 = force →
    (∀ i < 13, DriftMotion rom (v i) (v (i+1)) (saved i) (saved (i+1)) (air i) (raw i)) →
    AirSelection rom (saved 13) first →
    240 ≤ v 0 ∧ 25 ≤ saved 0 ∧ (∀ i ≤ 13, v i = v 0) ∧
      (∀ i < 13, air i = true ∧ raw i = 0 ∧ saved i = saved 13)

theorem impactRestriction (code : MotionCode rom) (wall : ImpedeBlock rom)
    (select : Selector.Selector rom) (high : 240 ≤ force) (fast : 696 ≤ first) :
    ImpactRestriction rom force first := by
  intro v saved air raw start eq moves release
  obtain ⟨same,coast⟩ := driftForce code wall select v saved air raw (n := 13)
    (by decide) start moves release (by omega)
  have := same 13 (by decide)
  refine ⟨by omega,?_,same,coast⟩
  rw [(coast 0 (by decide)).2.2]
  exact release.high code select (by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.driftForce
#print axioms Speedrun.Warps.Skid.impactRestriction
