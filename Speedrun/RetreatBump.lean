import Speedrun.RetreatFall

namespace Speedrun.Warps.Skid

/-- The first probe after the retreat is already within four pixels
of a row boundary. Only link the descent as far as each large reset.
A later landing is allowed if it does not supply another such reset. -/
def BumpFall (x v : Nat → Int) (l c : Nat) (w : Int) :=
  ∀ j, l ≤ j → j < c → LargeReset x v j →
    ∃ (y u : Nat → Int) (boundary : Int),
      boundary ≤ y l + 1024 ∧ w ≤ u l ∧ y j < boundary ∧
      ∀ t, l ≤ t → t < j →
        y t + u t ≤ y (t+1) ∧ min 1024 (u t + 96) ≤ u (t+1)

theorem BumpFall.pass (down : 0 ≤ w) (distance : 1024 ≤ fallTravel k w)
    (fall : BumpFall x v l c w) : ResetPass x v l c k := by
  apply ResetPass.fall
  intro i j lo gap hi _ last
  obtain ⟨y,u,boundary,low,speed,high,step⟩ := fall j (by omega) hi last
  have := fallTravel.bound (by omega : l+k ≤ j) down speed step
  omega

/-- Even if the movement before the retreat is unconstrained apart
from the horizontal envelope, only two extra updates can be bought
after it, beyond those paid for by large resets. -/
theorem BurstSteps.afterRetreat (steps : BurstSteps x v f (a+1) c) (start : v (a+1) ≤ 255)
    (time : c-(a+1) ≤ 15) (quiet : ¬ FastFour x v (a+1) c)
    (budget : slip x a c ≤ 927) (lo : a+1 ≤ d) (hi : d < c)
    (stop : v (d+1) ≤ 255) (drop : x (d+1)-x d ≤ -160)
    (pass : ResetPass x v (d+1) c k) :
    x c - x (d+1) ≤ 256*(k:Int)+128 := by
  have pre := steps.interval start time quiet (Nat.le_refl _) lo (by omega)
  have suffixSteps : BurstSteps x v f (d+1) c := fun t l h ↦ steps t (by omega) h
  have suffixQuiet : ¬ FastFour x v (d+1) c := by
    rintro ⟨t,l,h,gain,fast⟩
    exact quiet ⟨t,by omega,h,gain,fast⟩
  have post := suffixSteps.countBound stop (by omega : d+1+(c-(d+1)) ≤ c) (by omega) suffixQuiet
  rw [show d+1+(c-(d+1))=c by omega] at post
  have := pass.bound
  unfold slip at budget
  have length : c-(d+1) ≤ k+2 := by omega
  omega

def EarlyBump (x v : Nat → Int) (l c : Nat) :=
  ∃ d, l ≤ d ∧ d < c ∧
    (BackMove x v d ∨ (v (d+1) ≤ 255 ∧ x (d+1)-x d ≤ -160)) ∧
    ∃ k w, 0 ≤ w ∧ 1024 ≤ fallTravel k w ∧ BumpFall x v (d+1) c w ∧
      x (d+1) + 256*(k:Int)+128 < x c

/-- A rebound to speed byte one permits three pushes. A block bump
leaving even 13 subpixels of downward speed permits five. -/
theorem bumpThresholds :
    1024 ≤ fallTravel 3 256 ∧ 1024 ≤ fallTravel 5 13 ∧
    fallTravel 4 32 < 1024 ∧ fallTravel 2 288 < 1024 := by decide

theorem EarlyBump.excluded (steps : BurstSteps x v f (a+1) c) (start : v (a+1) ≤ 255)
    (time : c-(a+1) ≤ 15) (quiet : ¬ FastFour x v (a+1) c)
    (budget : slip x a c ≤ 927)
    (bump : EarlyBump x v (a+1) c) : False := by
  obtain ⟨d,lo,hi,back,k,w,down,dist,fall,early⟩ := bump
  obtain ⟨stop,drop⟩ := back.elim (fun h ↦ ⟨h.1,h.retreat steps start time quiet budget lo hi⟩) id
  have := steps.afterRetreat start time quiet budget lo hi stop drop (fall.pass down dist)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.EarlyBump.excluded
