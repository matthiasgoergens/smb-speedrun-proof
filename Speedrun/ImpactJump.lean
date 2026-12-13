import Speedrun.TurnBack
import Speedrun.DriftLanding
import Speedrun.LaunchBlock

namespace Speedrun.Warps.Skid
open Selector Offsets World11.Jump

theorem Call.walkAir (code : MotionCode rom)
    (call : Call rom i x y v w face next true) (low : v < 6400) :
    w ≤ 6399 ∧ w ≤ max 711 (v+416) := by
  have step := (call.bounds code).1
  by_cases pos : 256 ≤ v
  · refine ⟨(call.walkCap code pos).2 low (.inr rfl),?_⟩
    by_cases right : face = 1
    · have := step.right pos low right
      omega
    have := step.turn pos low (by rwa [← call.airFacing code rfl])
    omega
  have := step.gain
  omega

/-- Update j ends with the speed used to select the jump on j+1.
The final call ends at the raw position before a one-pixel correction. -/
structure ImpactRun (rom : ROM) (x : Nat → Int) (j a : Nat) (speed : Byte) : Prop where
  start : 50 ≤ j
  time : j < a
  trace : ∃ (raw v : Nat → Int), raw j = x j ∧ raw (a+1) = x (a+1)+256 ∧
    v 1 / 256 ≤ (speed.toNat : Int) ∧
    ∀ i ≤ a-j, ∃ face next air, (0 < i → air = true) ∧
      Call rom (i+1) (raw (j+i)) (raw (j+i+1)) (v i) (v (i+1)) face next air

private def limit (base : Int) (i : Nat) := min 6399 (base+416*(i : Int))

private theorem price {speed : Byte} (code : MotionCode rom) (run : ImpactRun rom x j a speed)
    (lo : 4095 ≤ base) (hi : base ≤ 6399) (slow : (speed.toNat : Int)*256+255 ≤ base) :
    lost x j + deficit (limit base) (a-j+1) + 256 ≤ lost x (a+1) := by
  obtain ⟨raw,v,start,finish,initial,calls⟩ := run.trace
  have steps (i : Nat) (h : i ≤ a-j) :
      v (i+1) ≤ limit base i ∧ raw (j+i+1) - raw (j+i) ≤ max 0 (16*(v (i+1)/256)) := by
    induction i with
    | zero =>
      obtain ⟨_,_,_,_,call⟩ := calls 0 h
      unfold limit
      simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero,Nat.reduceAdd]
      exact ⟨by omega,(call.bounds code).2.1⟩
    | succ i ih =>
      have old := (ih (by omega)).1
      obtain ⟨_,_,_,fly,call⟩ := calls (i+1) h
      rw [fly (by omega)] at call
      unfold limit at *
      have := call.walkAir code (by omega)
      exact ⟨by omega,(call.bounds code).2.1⟩
  have win : Window raw j (a-j+1) (limit base) := by
    intro i h
    have := steps i (by omega)
    unfold limit at *
    omega
  have loss := charge win
  rw [show j+(a-j+1)=a+1 by have := run.time; omega] at loss
  unfold lost at *
  omega

private theorem shortfall {k d : Nat} {base : Int}
    (row : base = 4095 ∧ d = 10 ∨ base = 6399 ∧ d = 12)
    (positive : 1 ≤ k) :
    2992 ≤ deficit (limit base) k + 384*max 0 ((d : Int)-k) := by
  by_cases small : k ≤ 12
  · have table : ∀ n : Fin 13, 1 ≤ n.val →
        2992 ≤ deficit (limit base) n.val + 384*max 0 ((d : Int)-n.val) := by
      rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
    exact table ⟨k,by omega⟩ positive
  have bound : 2992 ≤ deficit (limit base) k := by
    have large : 12 ≤ k := by omega
    clear small positive
    induction large with
    | refl => rcases row with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel
    | step => rw [deficit]; omega
  omega

/-- At least eight gains are needed. Even allowing arbitrary reversals,
the first of two gains separated by seven updates is too early for a
slow or medium launch to have reached its apex. -/
theorem ImpactRun.early {speed : Byte} (code : MotionCode rom)
    (run : ImpactRun rom x j a speed) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256) :
    ∃ i, a+1 ≤ i ∧ i+8 ≤ b ∧ x i ≤ x (a+1) ∧ x i < x (i+1) ∧
      (speed.toNat < 16 → i-j < 10) ∧ (speed.toNat < 25 → i-j < 12) := by
  obtain ⟨target,upper,_,room⟩ := candidate
  obtain ⟨_,drift,time,_,gain,_,_,_,v,f,trace,_⟩ := target
  obtain ⟨i,t,lo,sep,last,pos,adv,_⟩ := separated (k := 7) cap (by omega) (by omega)
  have recovery := (pairedRecovery trace).2
  have order := run.time
  have pre := mono room run.start (by omega)
  have first := opening.cost
  have deadline : lost x (a+1) - lost x j + 384*((i : Int)-a-1) ≤ 3232 := by
    unfold lost at *
    omega
  have age (base : Int) (d : Nat) (row : base = 4095 ∧ d = 10 ∨ base = 6399 ∧ d = 12)
      (low : (speed.toNat : Int)*256+255 ≤ base) : i-j < d := by
    have := price code run (base := base) (by omega) (by omega) low
    have := shortfall (k := a-j+1) row (by omega)
    omega
  exact ⟨i,lo,by omega,pos,adv,fun h ↦ age 4095 10 (.inl ⟨rfl,rfl⟩) (by omega),
    fun h ↦ age 6399 12 (.inr ⟨rfl,rfl⟩) (by omega)⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ImpactRun.early
