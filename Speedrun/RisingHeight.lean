import Speedrun.PlayerGravity
import Speedrun.RisingColumn

namespace Speedrun.Warps.Skid
open Selector World11.Jump

/-- Link the launch and the player gravity calls only until a
candidate correction. Allow any nonnegative force through the
selected gravity limit and arbitrary intervening register values. -/
structure RiseArc (rom : ROM) (cpu : CPU) (out : RAM) (y v : Nat → Int)
    (age : Nat) : Prop where
  entry : ∀ post, Selector.run rom (.before 0xb51c) post 80 0xb450 cpu = post out
  floor : 116 ≤ (cpu.ram 0xce).toNat ∧ (cpu.ram 0xce).toNat ≤ 176
  origin : y 0 = 256*((cpu.ram 0xce).toNat : Int) + (out 0x416).toNat
  init : v 0 = verticalSpeed out
  calls : ∀ k < age, ∃ g, g ≤ (if k = 0 then out 0x709 else out 0x70a).toNat ∧
    Integrate rom (y k) (v k) (y (k+1)) (v (k+1)) g

private theorem earlyArc (c : Class) (row : c = .slow ∨ c = .medium)
    (n : Nat) (slow : c = .slow → n < 10) (medium : n < 12) :
    (World11.Jump.envelope c n).2 < 0 ∧
    (2 ≤ n → (World11.Jump.envelope c n).1 < -7*256) ∧
    (3 ≤ n → (World11.Jump.envelope c n).1 < -8*256) := by
  have table : ∀ i : Fin 12, (c = .slow → i.val < 10) →
      (World11.Jump.envelope c i.val).2 < 0 ∧
      (2 ≤ i.val → (World11.Jump.envelope c i.val).1 < -7*256) ∧
      (3 ≤ i.val → (World11.Jump.envelope c i.val).1 < -8*256) := by
    rcases row with rfl | rfl <;> decide +kernel
  exact table ⟨n,medium⟩ slow

theorem RiseArc.bounds (tree : JumpTree rom) (code : PlayerGravity rom)
    (base : RiseStart rom x raw j a b cpu)
    (time : i < riseCount (cpu.ram 0x700) j a b)
    (arc : RiseArc rom cpu out y v (a+1+i-j)) :
    (∀ k < a+1+i-j, v (k+1) ≤ v k + (if k = 0 then out 0x709 else out 0x70a).toNat) ∧
    72*256 ≤ y (a+1+i-j) ∧ y (a+1+i-j) < 169*256 ∧
    (168*256 ≤ y (a+1+i-j) → i = 0 ∧ j+1 = a ∧ (cpu.ram 0xce).toNat = 176) := by
  let c := launchClass (cpu.ram 0x700)
  have low : cpu.ram 0x700 < 25 := base.low
  have row : c = .slow ∨ c = .medium := by
    simp only [c,launchClass,low,↓reduceIte]
    split <;> simp
  have order := base.impact.time
  have age : 2 ≤ a+1+i-j ∧ (c = .slow → a+1+i-j < 10) ∧ a+1+i-j < 12 := by
    unfold riseCount at time
    simp only [c,launchClass,low,↓reduceIte]
    split at time
    · omega
    · rename_i h
      have ne : ¬ cpu.ram 0x700 < 16 := h
      split
      · contradiction
      · simp
        omega
  let test : LaunchTest := fun frac high force first later ↦
    decide (frac = 0 ∧ 256*NES.signedByte high.toFin + (force.toNat : Int) = World11.Jump.launch c ∧
      (first.toNat : Int) = gravity c 0 ∧ (later.toNat : Int) = gravity c 1)
  have ok : initBytes test c = true := by unfold test; cases c <;> decide
  have got := launch_model tree cpu base.dry base.free base.pressed test
  rw [arc.entry,ok] at got
  obtain ⟨frac,speedEq,first,later⟩ := of_decide_eq_true got
  have start := arc.origin
  rw [frac] at start
  have zero : (0 : Byte).toNat = 0 := rfl
  rw [zero] at start
  have floor := arc.floor
  have state (k : Nat) (h : k ≤ a+1+i-j) :
      y 0 - 1024*(k : Int) ≤ y k ∧ y k ≤ y 0 + (World11.Jump.envelope c k).1 ∧
      -1024 ≤ v k ∧ v k ≤ (World11.Jump.envelope c k).2 ∧
      (∀ l < k, v (l+1) ≤ v l + (if l = 0 then out 0x709 else out 0x70a).toNat) := by
    induction k with
    | zero =>
      have init : v 0 = World11.Jump.launch c := arc.init.trans speedEq
      have bound : -1024 ≤ World11.Jump.launch c := by rcases row with h|h <;> rw [h] <;> decide
      simp [World11.Jump.envelope,init,bound]
    | succ k ih =>
      obtain ⟨left,right,lo,hi,prev⟩ := ih (by omega)
      obtain ⟨g,limit,step⟩ := arc.calls k h
      have up := (earlyArc c row k (by intro; have := age.2.1 ‹_›; omega) (by omega)).1
      obtain ⟨pos,vel⟩ := step.rise code (by omega) (by omega) (by omega)
      have add : (g : Int) ≤ gravity c k := by
        cases k with
        | zero => simp only [↓reduceIte] at limit; omega
        | succ k =>
          simp only [Nat.succ_ne_zero,↓reduceIte] at limit
          change (g : Int) ≤ gravity c 1
          omega
      rw [World11.Jump.envelope]
      generalize World11.Jump.envelope c k = e at *
      cases e
      dsimp only at *
      refine ⟨by omega,by omega,by omega,by omega,?_⟩
      intro l hl
      by_cases same : l = k
      · subst l; omega
      exact prev l (by omega)
  obtain ⟨left,right,_,_,steps⟩ := state (a+1+i-j) (by omega)
  obtain ⟨_,two,three⟩ := earlyArc c row _ age.2.1 age.2.2
  have := two age.1
  refine ⟨steps,by omega,by omega,?_⟩
  intro deep
  by_cases late : 3 ≤ a+1+i-j
  · have := three late
    omega
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.RiseArc.bounds
