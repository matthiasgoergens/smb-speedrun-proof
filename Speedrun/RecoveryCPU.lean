import Speedrun.MotionCap
import Speedrun.Recovery

namespace Speedrun.Selector
open NES World11.Accel Warps.Recovery

private theorem rest_brake (v : Velocity) (p : Pace) (h t : Bool)
    (buttons : Fin 4) (even : buttons.val % 2 = 0)
    (lo : 0 ≤ v.units) (hi : v.units ≤ 255) :
    (v.friction (physics false p h false t) buttons).units ≤ 255 := by
  have zero : v.speed.val = 0 := by
    simp only [Velocity.units,signedByte] at lo hi
    split at hi <;> split at lo <;> omega
  simp only [Velocity.friction,zero,even,show decide (0 = (1:Nat)) = false by decide,↓reduceIte]
  split
  · exact hi
  · obtain ⟨l,n,r,m,a⟩ := physics_limits false p h false t
    simp [speedLimit] at l m
    have ex := v.adjust_exact (physics false p h false t) false
      (by simp [signedByte,zero]) (by omega) (by omega) a
    simp only [Bool.false_eq_true,↓reduceIte] at ex
    unfold Velocity.units
    omega

private theorem ground_step (f : Frame) (i : Input) (ready : f.Ready)
    (p : Pace) (h t : Bool) (ok : p ≠ .swim)
    (buttons : Fin 4) (ground : i.air = false)
    (mask : i.mask.val % 2 = 0 → buttons.val % 2 = 0) :
    Ground f.velocity.units ((f.base i).friction (physics false p h false t) buttons).units
      f.moving f.face (f.next i).face := by
  have rule := f.rule i 22 ready (by omega)
  have skid := rule.skid
  have reset := rule.reset
  simp only [Frame.project,Frame.next,ground,Bool.false_eq_true,false_or] at skid reset
  have change := friction_change (f.base i) p h t buttons ok (f.base_bounded i ready)
  have gain := change.gain
  have small : (physics false p h false t).adder ≤ 456 := by
    cases p <;> cases h <;> cases t <;> decide
  constructor
  · intro lo hi left
    by_cases even : i.mask.val % 2 = 0
    · have := rest_brake (f.base i) p h t buttons (mask even) (by omega) (by omega)
      omega
    · have := skid trivial (by omega) (by omega) lo (by omega)
      omega
  · intro pos low away
    have dir := ready.2 pos
    by_cases zero : i.mask.val = 0
    · have same : (f.next i).face = f.face := by simp [Frame.next,zero]
      by_cases sameSpeed : (f.base i).units = f.velocity.units
      · have := change.brake (by omega) (mask (by omega))
        omega
      · omega
    · have ne : i.mask.val ≠ f.moving := by
        intro eq
        simp [Frame.next,ground,eq,dir] at away
      have := skid trivial zero ne (by omega) low
      omega

/-- At a reset, the saved absolute speed may be stale, so accept
either land table. At positive speed require the ordinary selector.
The filtered buttons may differ from those used for facing. -/
theorem motion_recovery (code : MotionCode rom) (s : CPU) (x : Byte)
    (f : Frame) (i : Input) (ready : f.Ready)
    (speed : velocity s.ram = f.base i)
    (face : (s.ram 0x33).toNat = f.face)
    (raw : (s.ram 12).toNat = i.mask.val)
    (buttons : Fin 4) (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (spring : s.ram 0x70e = 0)
    (land : ∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t)
    (table : 256 ≤ f.velocity.units →
      limits s.ram = physics false (f.mode i) f.fast false f.turn) :
    ∃ w : Velocity, Step f.velocity.units w.units f.face (f.next i).face ∧
      (i.air = false → Ground f.velocity.units w.units f.moving f.face (f.next i).face) ∧
      (256 ≤ f.velocity.units → f.velocity.units < 2816 → f.face = 1 →
        (f.next i).face ≠ 1 → w.units ≤ 228) ∧
      ∀ test : Int → Velocity → Nat → Bool,
        motion rom i.air s x (fun r _ ↦ test (position r).position.units (velocity r)
          (r 0x33).toNat) =
        test (((position s.ram).position.units + 16*(w.units/256)) % 16777216)
          w (f.next i).face := by
  let w := nextSpeed s.ram i.air buttons
  have bounded := f.base_bounded i ready
  have gain (p : Pace) (h t : Bool) (ok : p ≠ .swim)
      (eq : limits s.ram = physics false p h false t) :
      w.units ≤ max ((f.base i).units + (physics false p h false t).adder) 0 := by
    unfold w nextSpeed
    split
    · rw [speed]
      omega
    · rw [speed,eq]
      exact (friction_change _ _ _ _ _ ok bounded).gain
  obtain ⟨p,h,t,ok,eq⟩ := land
  have rule := f.rule i 22 ready (by omega)
  refine ⟨w,?_,?_,?_,?_⟩
  · by_cases pos : 256 ≤ f.velocity.units
    · have pace : f.mode i ≠ .swim := by
        rcases rule.pace with e|e <;> simp [e]
      exact ofGain rule (gain _ _ _ pace (table pos))
    · have := gain p h t ok eq
      have reset := rule.reset
      simp only [Frame.project] at reset
      have small : (physics false p h false t).adder ≤ 456 := by
        cases p <;> cases h <;> cases t <;> decide
      constructor <;> intros <;> omega
  · intro ground
    have noRight : i.mask.val % 2 = 0 → buttons.val % 2 = 0 := by
      rw [← raw,← filtered]
      generalize s.ram 12 = d
      have bit (u : Byte) : u.getLsbD 0 = decide (u.toNat % 2 = 1) := by
        revert u
        decide +kernel
      have eq := bit (d &&& s.ram 0x490)
      rw [BitVec.getLsbD_and,bit d] at eq
      intro even
      by_cases odd : (d &&& s.ram 0x490).toNat % 2 = 1
      · rw [odd,even] at eq
        simp at eq
      · omega
    unfold w nextSpeed
    simp only [ground,Bool.false_eq_true,false_and,↓reduceIte,speed,eq]
    exact ground_step f i ready p h t ok buttons ground noRight
  · intro pos low right away
    have dir := ready.2 pos
    have ground : i.air = false := by
      cases e : i.air
      · rfl
      · simp [Frame.next,e,right] at away
    have nz : i.mask.val ≠ 0 := by
      intro zero
      simp [Frame.next,zero,right] at away
    have mismatch : i.mask.val ≠ f.moving := by
      intro same
      simp [Frame.next,ground,same,dir] at away
    have zero := rule.skid ground nz mismatch (Int.le_trans (by decide) pos) low
    have pace : f.mode i ≠ .swim := by
      rcases rule.pace with e|e <;> simp [e]
    have g := gain _ _ _ pace (table pos)
    have ad := rule.adder
    simp only [Frame.project,right,dir,↓reduceIte] at ad
    repeat' split at ad
    all_goals omega
  · intro test
    have right : (s.ram 0x456).toNat < 128 := by
      change (limits s.ram).right.val < 128
      rw [eq]
      cases p <;> simp [physics] <;> decide
    rw [motion_facing code i.air s x buttons filtered right
      (fun q z d ↦ test q.position.units z d.toNat)]
    have same : (facing s.ram i.air 0x33).toNat = (f.next i).face := by
      have zero : s.ram 12 = 0 ↔ i.mask.val = 0 := by simp [← BitVec.toNat_inj,raw]
      simp only [facing,Frame.next,zero]
      split <;> assumption
    have units : w.units / 256 = signedByte w.speed := by unfold Velocity.units; omega
    have result := ((position s.ram).move_correct w.speed).1
    rw [HorizontalPosition.integrate_units,← units] at result
    simp only [same,spring,PlayerX.playerMove,show (0 : Byte).toFin = 0 by rfl,↓reduceIte]
    exact congrArg (fun z ↦ test z w (f.next i).face) result

end Speedrun.Selector
#print axioms Speedrun.Selector.motion_recovery
