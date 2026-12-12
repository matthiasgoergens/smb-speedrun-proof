import Speedrun.SelectorSpec
import Speedrun.AccelModel

namespace Speedrun.Selector

open World11.Accel NES

/-- Caller obligations at the two routine boundaries. The timer is
already decremented when the horizontal selector is called. -/
structure Entry (ram : RAM) (s : Frame) (i : Input) : Prop where
  absolute : (ram 0x700).toNat = s.magnitude
  running : (ram 0x703).toNat = s.running
  moving : (ram 0x45).toNat = s.moving
  face : (ram 0x33).toNat = s.face
  timer : (ram 0x783).toNat = s.timer - 1
  direction : (ram 0xc).toNat = i.mask.val
  button : ((ram 0xa &&& 64) != 0) = (i.pad / 64 % 2 == 1)
  air : (ram 0x1d != 0) = i.air
  pad : (ram 0x6fc).toNat = i.pad
  speed : (ram 0x57).toNat = s.velocity.speed.val
  force : (ram 0x705).toNat = s.velocity.force.val

variable {rom : ROM} {s : Frame} {i : Input} {ram : RAM}

theorem animation_model (verified : Animation rom) (e : Entry ram s i)
    (ground : i.air = false) (a y : Byte) (z c : Bool) :
    check rom (fun m => both (equal (m 0x703) (BitVec.ofNat 8 (s.nextRunning i)))
      (both (equal (m 0x45) (BitVec.ofNat 8 (if s.skid i then s.face else s.moving)))
      (both (equal (m 0x57) ⟨(s.base i).speed⟩) (equal (m 0x705) ⟨(s.base i).force⟩))))
      30 0xb58f ⟨ram,a,y,z,c⟩ = true := by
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

end Speedrun.Selector
