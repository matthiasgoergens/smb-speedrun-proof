import Speedrun.FallLaunch

namespace Speedrun.Warps.Skid
open Selector World11.Bonus

/-- Before the first non-advancing tick, positive movement is
accompanied by descending probes in the four foot bands. The pause
may itself be a landing. No flight is assumed after it. -/
structure BeforePause (x : Nat → Int) (a b t hold delay : Nat) : Prop where
  lo : 1 ≤ hold
  hi : hold ≤ 32
  time : a+1 ≤ t ∧ t ≤ b
  prior : ∀ i, a+1 ≤ i → i < t →
    let s := (launch hold).after (delay+(i-(a+1)))
    x i < x (i+1) ∧ 0 ≤ s.v ∧ -59*256 ≤ s.y ∧ s.y < 0 ∧ 1280 ≤ s.y%4096
  stop : t < b → x (t+1) ≤ x t

theorem BeforePause.short (p : BeforePause x a b t hold delay) : t ≤ a+8 := by
  apply Nat.le_of_not_gt
  intro long
  obtain ⟨_,down,_,_,inside⟩ := p.prior (a+1) (by omega) (by omega)
  rw [Nat.sub_self,Nat.add_zero] at down inside
  obtain ⟨k,_,time,cross⟩ := launchCrosses p.lo p.hi delay 0 0 down (by simpa)
  have missed := (p.prior (a+1+k) (by omega) (by omega)).2.2.2.2
  rw [show a+1+k-(a+1) = k by omega] at missed
  simp only [Int.mul_zero,Int.zero_add] at cross
  omega

theorem firstPause (code : MotionCode rom) (wall : ImpedeBlock rom)
    (index : Index.Code rom bg hs pcs) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) (hit : FirstWall rom x b v f air)
    (calls : ∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1)))
    (p : BeforePause x a b t hold delay) :
    b = a+12 ∧ t ≤ a+8 ∧ 256 ≤ slip x a b ∧ slip x a b ≤ 367 ∧
    (∀ i, a+1 ≤ i → i < b → i ≠ t → 145 ≤ x (i+1) - x i) ∧
    (∀ j, t < j → j ≤ b → 256*((j : Int)-a-2)-111 ≤ x j - x (a+1) ∧
      x j - x (a+1) ≤ 256*((j : Int)-a-2)) := by
  have rows := (firstWall code wall room short endpt candidate opening seq hit).2
  have len := p.short
  have start := p.time.1
  have stuck := p.stop (by omega)
  obtain ⟨clock,lo,hi,others,rest⟩ :=
    pauseBounds code wall index room short endpt candidate opening seq hit calls start
      (by omega : t < b) stuck
  exact ⟨clock,len,lo,hi,others,rest⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.firstPause
