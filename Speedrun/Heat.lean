import Speedrun.SkidCPU

namespace Speedrun.Warps.Skid

/-- Running flag restrictions when the incoming speed byte is 1..24.
Turning to face Right on the ground clears the flag. A cold update
ending away from Right cannot use the running gain. -/
structure HeatStep (v w : Int) (face next : Nat) (hot warm : Bool) : Prop where
  keep : hot = false → warm = false
  clear : face ≠ 1 → next = 1 → warm = false
  away : hot = false → next ≠ 1 → w ≤ v + 304
  turn : hot = false → face = 1 → next ≠ 1 → w ≤ v + 152

end Speedrun.Warps.Skid
