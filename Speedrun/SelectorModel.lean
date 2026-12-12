import Speedrun.SelectorSpec
import Speedrun.AccelModel

namespace Speedrun.Selector

open World11.Accel NES

structure Shared (ram : RAM) (s : Frame) : Prop where
  absolute : (ram 0x700).toNat = s.magnitude
  running : (ram 0x703).toNat = s.running
  moving : (ram 0x45).toNat = s.moving
  face : (ram 0x33).toNat = s.face

/-- The timer has already decremented on entry to the selector. -/
structure SelectorEntry (ram : RAM) (s : Frame) (i : Input) : Prop extends Shared ram s where
  timer : (ram 0x783).toNat = s.timer - 1
  direction : (ram 0xc).toNat = i.mask.val
  button : ((ram 0xa &&& 64) != 0) = (i.pad / 64 % 2 == 1)
  air : (ram 0x1d != 0) = i.air

/-- The selector may have refreshed the timer before this call. -/
structure AnimationEntry (ram : RAM) (s : Frame) (i : Input) : Prop extends Shared ram s where
  pad : (ram 0x6fc).toNat = i.pad
  speed : (ram 0x57).toNat = s.velocity.speed.val
  force : (ram 0x705).toNat = s.velocity.force.val

variable {rom : ROM} {s : Frame} {i : Input} {ram : RAM}

theorem animation_model (verified : Animation rom) (e : AnimationEntry ram s i)
    (ground : i.air = false) (a y : Byte) (z c n : Bool) :
    check rom (fun m => both (equal (m 0x703) (BitVec.ofNat 8 (s.nextRunning i)))
      (both (equal (m 0x45) (BitVec.ofNat 8 (if s.skid i then s.face else s.moving)))
      (both (equal (m 0x57) ⟨(s.base i).speed⟩) (equal (m 0x705) ⟨(s.base i).force⟩))))
      30 0xb58f ⟨ram,a,y,z,c,n⟩ = true := by
  have raw : (ram 0x6fc &&& 3#8).toNat = i.pad % 4 := by
    rw [BitVec.toNat_and,e.pad]
    exact Nat.and_two_pow_sub_one_eq_mod i.pad 2
  have low : (ram 0x6fc &&& 127#8).toNat = i.pad % 128 := by
    rw [BitVec.toNat_and,e.pad]
    exact Nat.and_two_pow_sub_one_eq_mod i.pad 7
  have m := e.moving
  have f := e.face
  have v := e.absolute
  have r := e.running
  have skid : s.skid i = ((ram 0x6fc &&& 127) != 0 && (ram 0x6fc &&& 3) != ram 0x45 &&
      ram 0x700 < 11) := by
    rw [Bool.eq_iff_iff]
    simp [Frame.skid,ground,← BitVec.toNat_inj,BitVec.lt_def,-BitVec.toNat_and,m,v]
    rw [low,raw]
    exact fun _ => Iff.rfl
  apply verified
  · simp [Frame.nextRunning,ground,← BitVec.toNat_inj,BitVec.le_def,-BitVec.toNat_and,m,v]
    rw [low,raw]
    repeat' split
    all_goals first | rfl | omega
  · rw [skid]
    split <;> simp [← BitVec.toNat_inj] <;> omega
  · have h := e.speed
    simp only [Frame.base,skid]
    split
    · rfl
    · exact BitVec.eq_of_toNat_eq h.symm
  · have h := e.force
    simp only [Frame.base,skid]
    split
    · rfl
    · exact BitVec.eq_of_toNat_eq h.symm

theorem selector_all (verified : Selector rom) (e : SelectorEntry ram s i)
    (land : ram 0x74e ≠ 0) (a y : Byte) (z c n : Bool) :
    let p := physics false (s.mode i) s.fast (ram 0xe == 7) s.turn
    check rom (fun m => both
      (equal (m 0x783) (BitVec.ofNat 8 (if s.refresh i then 10 else s.timer - 1)))
      (both (equal (m 0x450) ⟨p.left⟩) (both (equal (m 0x456) ⟨p.right⟩)
      (both (equal (m 0x702) (BitVec.ofNat 8 p.adder))
        (equal (m 0x701) (BitVec.ofNat 8 (p.adder / 256)))))))
      48 0xb51c ⟨ram,a,y,z,c,n⟩ = true := by
  have same : (ram 0xc == ram 0x45) = (i.mask.val == s.moving) := by
    rw [Bool.eq_iff_iff]
    simp [← BitVec.toNat_inj,e.direction,e.moving]
  have active : (ram 0x783 != 0) = decide (0 < s.timer - 1) := by
    rw [Bool.eq_iff_iff]
    simp [← BitVec.toNat_inj,e.timer]
    omega
  have pace : s.mode i = .run ∨ s.mode i = .walk := by
    unfold Frame.mode
    split <;> split <;> simp
  apply verified ram a y z c n land (decide (s.mode i = .run)) s.fast s.turn
  · rw [e.air,same,e.button,active]
    rw [Bool.eq_iff_iff]
    simp [Frame.mode,BitVec.le_def,e.absolute]
    split <;> simp <;> omega
  · rw [Bool.eq_iff_iff]
    simp [Frame.fast,← BitVec.toNat_inj,BitVec.le_def,e.absolute,e.running]
  · rw [Bool.eq_iff_iff]
    simp [Frame.turn,← BitVec.toNat_inj,e.face,e.moving]
  · have ground : (ram 0x1d == 0) = !i.air := by rw [Bool.eq_iff_iff,← e.air]; simp
    rw [ground,same,e.button]
    unfold Frame.refresh
    split
    · rfl
    · rw [← e.timer]; simp
  all_goals
    rcases pace with h | h <;> rw [h] <;> cases s.fast <;> cases s.turn <;>
      by_cases entry : ram 0xe = 7
    all_goals first | (rw [entry]; decide) | decide | (simp only [ite_eq_right entry,
      show (ram 0xe == 7) = false from beq_eq_false_iff_ne.mpr entry]; decide)

theorem selector_model (verified : Selector rom) (e : SelectorEntry ram s i)
    (land : ram 0x74e ≠ 0) (normal : ram 0xe ≠ 7) (a y : Byte) (z c n : Bool) :
    let p := physics false (s.mode i) s.fast false s.turn
    check rom (fun m => both
      (equal (m 0x783) (BitVec.ofNat 8 (if s.refresh i then 10 else s.timer - 1)))
      (both (equal (m 0x450) ⟨p.left⟩) (both (equal (m 0x456) ⟨p.right⟩)
      (both (equal (m 0x702) (BitVec.ofNat 8 p.adder))
        (equal (m 0x701) (BitVec.ofNat 8 (p.adder / 256)))))))
      48 0xb51c ⟨ram,a,y,z,c,n⟩ = true := by
  simpa only [show (ram 0xe == 7) = false from beq_eq_false_iff_ne.mpr normal] using
    selector_all verified e land a y z c n

end Speedrun.Selector

#print axioms Speedrun.Selector.animation_model
#print axioms Speedrun.Selector.selector_model
