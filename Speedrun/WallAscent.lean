import Speedrun.DriftWalk

namespace Speedrun.Warps.Skid
open Selector NES

/-- Permit any sequence of ordinary upward accelerations through
144 subpixels per update. Launch height may include a fraction. -/
inductive Ascent : Int → Int → Prop
  | launch : y < 129*256 → -1280 ≤ v → v ≤ -1024 → Ascent y v
  | move : Ascent y v → v < 0 → v ≤ w → w ≤ v+144 → Ascent (y+v) w

/-- Even with maximum deceleration at launch, a jump still in the
strip starting at 113 cannot turn down on the next update. -/
theorem Ascent.speed (path : Ascent y v) (height : 113*256 ≤ y) :
    -1280 ≤ v ∧ v ≤ -160 := by
  suffices -1280 ≤ v ∧
      ((y < 33024 ∧ v ≤ -1024) ∨ (y < 32000 ∧ v ≤ -880) ∨
       (y < 31120 ∧ v ≤ -736) ∨ (y < 30384 ∧ v ≤ -592) ∨
       (y < 29792 ∧ v ≤ -448) ∨ (y < 29344 ∧ v ≤ -304) ∨
       (y < 29040 ∧ v ≤ -160)) by
    omega
  induction path with
  | launch => omega
  | move _ neg lo hi ih =>
    have := ih (by omega)
    omega

/-- The approach from above and a rising entry in the seven pixels
immediately below it form one invariant until the release. -/
def Above (u : LowerState) (y v : Int) :=
  u.y ≤ 112 ∨ (u.y ≤ 119 ∧ u.vy.msb = true ∧ y/256 = u.y ∧ v < 0 ∧ Ascent y v)

def RisingUpdate (rom : ROM) (y v z w : Int) (next : LowerState) :=
  ∃ g, g ≤ 144 ∧ Integrate rom y v z w g ∧ z/256 = next.y ∧
    (w < 0 → next.vy.msb = true)

theorem Above.rise (gravity : PlayerGravity rom) (start : Above u y v)
    (high : 113 ≤ u.y) (move : RisingUpdate rom y v z w next) : Above next z w := by
  rcases start with low | ⟨top,_,pixel,up,path⟩
  · omega
  obtain ⟨g,cap,step,pos,sign⟩ := move
  obtain ⟨lo,hi⟩ := path.speed (by omega)
  obtain ⟨eq,force⟩ := step.rise gravity (by omega) lo up
  subst z
  exact .inr ⟨by omega,sign (by omega),pos,by omega,path.move up (by omega) (by omega)⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.Above.rise
