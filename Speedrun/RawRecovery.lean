import Speedrun.RecoveryCache
import Speedrun.FirstWallRun

namespace Speedrun.Warps.Skid.PadMotion
open Offsets

def RawSamples (rom : Selector.ROM) (x : Nat → Int) (b : Nat)
    (v : Nat → Int) (f : Nat → Nat) (endpt : Nat) :=
  ∀ j, j < endpt → (j = crossingIndex v f ∨ (16 ≤ j ∧ f 16 = 1)) →
    threshold j ≤ v j → x (b+j) < x (b+j+1) →
    Raw rom x b v f j

theorem RawSamples.project (code : PairCode rom) (trace : Recovery.Trace x 213 21 v f)
    (deadline : lost x (213+21) ≤ 21616) (obs : RawSamples rom x 213 v f k) (hi : k ≤ 19) :
    Samples rom x 213 v f k := by
  intro j time take fast gain
  have lo : 14 ≤ j := by unfold crossingIndex at take; split at take <;> omega
  have reach (i : Nat) (l : j ≤ i) (h : i ≤ 21) :
      x (213+i) ≤ x (213+j) + 640*((i:Int)-j) := by
    induction l with
    | refl => omega
    | @step i _ ih =>
      have := ih (by omega)
      have := recovery_window trace (k := 21) (by decide) (by decide) i h
      rw [Nat.succ_eq_add_one,← Nat.add_assoc]
      omega
  have := reach 21 (by omega) (by omega)
  unfold lost at deadline
  exact (obs j time take fast gain).observed code.movement code.direction trace
    lo (by omega) fast (by omega)

end Speedrun.Warps.Skid.PadMotion

namespace Speedrun.Warps.Skid.PipeScroll

/-- At release tick 213 use pad-entry states with no speed cache,
direction, friction table or animation result supplied as a law. -/
abbrev RawRecovery (rom : Selector.ROM) (x : Nat → Int) (a n : Nat) :=
  LateRecoveryWith x a 213 n (PadMotion.RawSamples rom x 213)

theorem RawRecovery.project (code : PairCode rom) (pads : PadMotion.Code rom)
    (candidate : FourTwo.Contender x a 213)
    (obs : RawRecovery rom x a n) : WorldStore.ReleaseCheck rom x a 213 n := by
  change LateRecovery rom x a 213 n
  apply PadRecovery.project pads
  intro final near
  obtain ⟨entry,v,f,r,fast⟩ := obs final near
  refine ⟨entry,v,f,r,fun high band moving ↦ ?_⟩
  obtain ⟨samples,long⟩ := fast high band moving
  exact ⟨samples.project code r candidate.2.1 (by unfold probes; split <;> decide),long⟩

#print axioms RawRecovery.project
end Speedrun.Warps.Skid.PipeScroll
