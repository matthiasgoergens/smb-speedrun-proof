import Speedrun.PlayerGravity
import Speedrun.AirLanding

namespace Speedrun.Warps.Skid
open Selector NES

/-- From the dry jump gate to the raw height before the head probe.
Carry packed height and velocity through each gravity call, allowing
the force byte to vary independently on every update. -/
def CornerHeight (rom : ROM) (base k h : Nat) :=
  ∃ (s : CPU) (out : RAM) (y v : Nat → Int),
    s.ram 0x704 = 0 ∧ s.ram 0x1d = 0 ∧ (s.ram 0xce).toNat = base ∧
    (∀ post, run rom (.before 0xb51c) post 80 0xb450 s = post out) ∧
    out 0x1d ≠ 0 ∧ y 0 = 256*(base : Int) + (out 0x416).toNat ∧
    v 0 = verticalSpeed out ∧ y (k+1)/256 = h ∧
    ∀ j ≤ k, ∃ g, Integrate rom (y j) (v j) (y (j+1)) (v (j+1)) g

private theorem CornerHeight.range (jump : JumpTree rom) (gravity : PlayerGravity rom)
    (lo : 144 ≤ base) (hi : base ≤ 176) (time : k < 6)
    (path : CornerHeight rom base k h) : base ≤ h + 5*(k+1) ∧ h + 4 ≤ base := by
  obtain ⟨s,out,y,v,dry,ground,_,entry,air,origin,init,pixel,calls⟩ := path
  have free : s.ram 0x1d ≠ 3 := by rw [ground]; decide
  have taken : launch s.ram = true := by
    have test := gate_of_tree jump s.ram s.a s.y s.zero s.carry s.negative
      (fun state _ _ _ _ _ _ _ _ _ ↦ state == 0) dry free
    change run rom _ _ _ _ s = _ at test
    rw [entry] at test
    cases h : launch s.ram with
    | true => rfl
    | false =>
      simp [h,observe,ground] at test
      exact False.elim (air test)
  let test : LaunchTest := fun frac high low _ _ ↦
    let velocity := 256*signedByte high.toFin + (low.toNat : Int)
    decide (frac.toNat = 0 ∧ -1280 ≤ velocity ∧ velocity ≤ -1024)
  have got := launch_model jump s dry free taken test
  have ok : initBytes test (launchClass (s.ram 0x700)) = true := by
    cases launchClass (s.ram 0x700) <;> decide
  rw [entry,ok] at got
  have data : (out 0x416).toNat = 0 ∧ -1280 ≤ verticalSpeed out ∧
      verticalSpeed out ≤ -1024 := of_decide_eq_true got
  -- The second move gains at least another 769 subpixels. The first
  -- possible downward move, on update six, can spend at most 251.
  have live (j : Nat) (age : j ≤ k+1) :
      y 0 - 1280*(j : Int) ≤ y j ∧ (0 < j → y j ≤ y 0 - 1024) ∧
      (2 ≤ j → j ≤ 5 → y j ≤ y 0 - 1793) ∧
      -1280 ≤ v j ∧ v j ≤ -1024 + 255*(j : Int) := by
    induction j with
    | zero => omega
    | succ j ih =>
      obtain ⟨bottom,top,extra,slow,fast⟩ := ih (by omega)
      obtain ⟨g,step⟩ := calls j (by omega)
      have cap : g ≤ 255 := by
        obtain ⟨t,_,_,rfl,_⟩ := step
        omega
      by_cases down : 0 ≤ v j
      · have := extra (by omega) (by omega)
        obtain ⟨pos,speed⟩ := step.descendExact gravity (by omega) down (by omega)
        split at speed <;> omega
      obtain ⟨pos,speed⟩ := step.rise gravity (by omega) slow (by omega)
      by_cases first : j = 0
      · subst j; omega
      have := top (by omega)
      by_cases second : j = 1
      · omega
      have := extra (by omega) (by omega)
      omega
  have := live (k+1) (by omega)
  omega

theorem CornerHeight.bounds (jump : JumpTree rom) (gravity : PlayerGravity rom)
    (lo : 144 ≤ base) (hi : base ≤ 176) (time : k < 5)
    (path : CornerHeight rom base k h) : base ≤ h + 5*(k+1) ∧ h < base := by
  have := path.range jump gravity lo hi (by omega)
  omega

theorem CornerHeight.six (jump : JumpTree rom) (gravity : PlayerGravity rom)
    (lo : 144 ≤ base) (hi : base ≤ 176) (time : k < 6)
    (path : CornerHeight rom base k h) : base ≤ h + 5*(k+1) ∧ h < base := by
  have := path.range jump gravity lo hi time
  omega

theorem CornerHeight.first (jump : JumpTree rom) (gravity : PlayerGravity rom)
    (lo : 144 ≤ base) (hi : base ≤ 176) (path : CornerHeight rom base 0 h) :
    h + 4 = base ∨ h + 5 = base := by
  have := path.range jump gravity lo hi (by decide)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.CornerHeight.bounds
#print axioms Speedrun.Warps.Skid.CornerHeight.six
#print axioms Speedrun.Warps.Skid.CornerHeight.first
