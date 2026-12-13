import Speedrun.Impede

namespace Speedrun.Selector

/-- Either wall correction clears the speed byte. A positive speed byte at
return therefore certifies unchanged position and packed velocity. -/
theorem retained {rom : ROM} (code : ImpedeBlock rom) (s : CPU) {x v : Int}
    (pos : 256 ≤ v)
    (out : check rom (fun m ↦ decide (coord m = x ∧ (velocity m).units = v))
      36 0xdf4b s = true) :
    coord s.ram = x ∧ (velocity s.ram).units = v := by
  have loc (m : RAM) (b : Byte) : coord (blockSide m b) = coord m := rfl
  have vel (m : RAM) (b : Byte) : velocity (blockSide m b) = velocity m := rfl
  have stopped (lo hi : Byte) : (velocity (push s.ram lo hi)).units ≠ v := by
    change (0 : Int) + (s.ram 0x705).toNat ≠ v
    omega
  rw [code] at out
  simp only [loc,vel,stopped,and_false,choose,decide_false] at out
  repeat' split at out
  all_goals first | contradiction | exact of_decide_eq_true out

end Speedrun.Selector
#print axioms Speedrun.Selector.retained
