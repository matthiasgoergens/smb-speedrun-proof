import Speedrun.LaunchBlock
import Speedrun.AccelRoute

namespace Speedrun.Selector
open World11 NES

/-- Observe the state as execution reaches horizontal table selection.
Coordinates use the integer launch height as the vertical origin. -/
structure Flight (rom : ROM) (n : Nat) where
  cpu : CPU
  out : RAM
  land : cpu.ram 0x704 = 0
  free : cpu.ram 0x1d ≠ 3
  start : launch cpu.ram = true
  reached : ∀ post : RAM → Bool,
    run rom (.before 0xb51c) post 80 0xb450 cpu = post out
  y : Nat → Int
  v : Nat → Int
  offset : y 0 = (out 0x416).toNat
  speed : v 0 = 256 * signedByte (out 0x9f).toFin + (out 0x433).toNat
  motion : ∀ i < n, y (i+1) ≤ y i + v i ∧
    v (i+1) ≤ v i + (if i = 0 then out 0x709 else out 0x70a).toNat
  later : 0 < n
  floor : 0 ≤ y n

namespace Flight

variable {rom : ROM} {n : Nat} (code : JumpTree rom) (f : Flight rom n)

include code f in
theorem bounds :
    let c := launchClass (f.cpu.ram 0x700)
    f.y 0 = 0 ∧ f.v 0 = Jump.launch c ∧
    ∀ i < n, f.y (i+1) ≤ f.y i + f.v i ∧
      f.v (i+1) ≤ f.v i + Jump.gravity c i := by
  let c := launchClass (f.cpu.ram 0x700)
  let test : LaunchTest := fun frac high low first later =>
    decide (frac.toNat = 0 ∧ 256 * signedByte high.toFin + (low.toNat : Int) = Jump.launch c ∧
      (first.toNat : Int) = Jump.gravity c 0 ∧ (later.toNat : Int) = Jump.gravity c 1)
  have ok : initBytes test c = true := by
    unfold test
    cases c <;> decide
  have got := launch_model code f.cpu f.land f.free f.start test
  rw [f.reached,ok] at got
  obtain ⟨frac,speed,first,later⟩ := of_decide_eq_true got
  refine ⟨by rw [f.offset,frac]; rfl, f.speed.trans speed, ?_⟩
  intro i hi
  obtain ⟨dy,dv⟩ := f.motion i hi
  refine ⟨dy,?_⟩
  cases i with
  | zero => simpa only [↓reduceIte,first] using dv
  | succ k =>
    simp only [Nat.succ_ne_zero,↓reduceIte,later] at dv
    exact dv

include code f in
theorem landing : 21 ≤ n := by
  obtain ⟨pos,speed,motion⟩ := bounds code f
  exact Jump.landing _ _ _ n pos speed motion f.later f.floor

include code f in
theorem flat (input : Nat → Accel.Input) (j : Nat)
    (span : ∀ i, j ≤ i → i < j+n → (input i).air = true) : Accel.Flat input (j+n) := by
  obtain ⟨pos,speed,motion⟩ := bounds code f
  exact ⟨j,n,_,f.y,f.v,rfl,span,pos,speed,motion,f.later,f.floor⟩

end Flight
end Speedrun.Selector

#print axioms Speedrun.Selector.Flight.landing
#print axioms Speedrun.Selector.Flight.flat
