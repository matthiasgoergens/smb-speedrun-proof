import Speedrun.RetreatSpeed

namespace Speedrun.Warps.Skid
open Selector NES

/-- No launch, input, horizontal movement or initial velocity trace is
required. Two calls using a common falling force bound that force. -/
theorem RetreatBand.forceBound (band : RetreatBand x v y u 201 212 row)
    (first : LargeReset x v 203) (last : LargeReset x v 211)
    (gravity : PlayerGravity rom)
    (one : Integrate rom (y 203) (u 203) (y 204) (u 204) g)
    (two : Integrate rom (y 204) (u 204) (y 205) (u 205) g) : g ≤ 105 := by
  obtain ⟨low,high,down,steps⟩ := band.span 203 211 (by decide) (by decide) (by decide)
    first last
  have a := steps 203 (by decide) (by decide)
  have b := steps 204 (by decide) (by decide)
  simp only [Nat.reduceAdd] at a b
  have c := one.afterWrap gravity down (by omega)
  have d := two.afterWrap gravity (by omega) (by omega)
  apply Classical.byContradiction
  intro bad
  have speed : 212 ≤ u 205 := by split at c <;> split at d <;> omega
  have distance := fallTravel.bound (by decide : 205+6 ≤ 211) (by decide : (0:Int) ≤ 212)
    speed (fun t l h ↦ steps t (by omega) h)
  rw [show fallTravel 6 212 = 2712 by decide] at distance
  split at c <;> omega

/-- The launch need only supply the saved rate. Recovery from a stale
speed byte is allowed, with no assumptions on the approach or jump age. -/
theorem RetreatBand.mediumOnly (band : RetreatBand x v y u 201 212 row)
    (first : LargeReset x v 203) (last : LargeReset x v 211)
    (code : PairCode rom) (gravity : PlayerGravity rom) (air : Air.Code rom)
    (cpu : CPU) (g : Byte)
    (dry : cpu.ram 0x704 = 0) (free : cpu.ram 0x1d ≠ 3)
    (pressed : Selector.launch cpu.ram = true)
    (seen : run rom (.before 0xb51c) (fun m ↦ m 0x70a == g) 80 0xb450 cpu = true)
    (one : Air.Step rom (y 203) (u 203) (y 204) (u 204) g.toNat)
    (two : Air.Step rom (y 204) (u 204) (y 205) (u 205) g.toNat) :
    16 ≤ (cpu.ram 0x700).toNat ∧ (cpu.ram 0x700).toNat < 25 ∧ g = 96 := by
  obtain ⟨_,_,down,steps⟩ := band.span 203 211 (by decide) (by decide) (by decide) first last
  have step := steps 203 (by decide) (by decide)
  simp only [Nat.reduceAdd] at step
  have bound := band.forceBound first last gravity (one.integrate air code.movement down)
    (two.integrate air code.movement (by omega))
  let test : LaunchTest := fun _ _ _ _ saved ↦ saved == g
  change run rom (.before 0xb51c) (Selector.vertical test) 80 0xb450 cpu = true at seen
  rw [launch_model code.jump cpu dry free pressed test] at seen
  unfold launchClass at seen
  simp only [BitVec.lt_def,show (16 : Byte).toNat = 16 by rfl,
    show (25 : Byte).toNat = 25 by rfl] at seen
  split at seen
  · have eq := beq_iff_eq.mp (show (112 : Byte) == g from seen)
    subst g
    contradiction
  split at seen
  · exact ⟨by omega,by omega,(beq_iff_eq.mp (show (96 : Byte) == g from seen)).symm⟩
  have eq := beq_iff_eq.mp (show (144 : Byte) == g from seen)
  subst g
  contradiction

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.RetreatBand.forceBound
#print axioms Speedrun.Warps.Skid.RetreatBand.mediumOnly
