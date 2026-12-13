import Speedrun.RisingHeight

namespace Speedrun.Warps.Skid
open Selector World11.Jump

/-- The non-swimming force selector, including the early release
height check. A and previous A may be unrelated. -/
def ForceCode (rom : ROM) :=
  ∀ (s : CPU) (test : Byte → Bool),
    run rom (.before 0xb3ac) (fun m ↦ test (m 0x709)) 20 0xb376 (s.store 0x704 0) =
      let m := s.ram
      let keep := test (m 0x709)
      let fall := test (m 0x70a)
      let held := mask (mask (m 10) 128) (m 13)
      let rise := (arithmetic (m 0x708) (m 0xce) false true).1
      choose (inv (m 0x9f).msb) fall (choose (inv (equal held 0)) keep
        (choose (inv (ge rise (m 0x706))) keep fall))

def SelectForce (rom : ROM) (prev fall current : Byte) :=
  ∃ s : CPU, s.ram 0x709 = prev ∧ s.ram 0x70a = fall ∧
    run rom (.before 0xb3ac) (fun m ↦ m 0x709 == current) 20 0xb376 (s.store 0x704 0) = true

theorem SelectForce.choice (code : ForceCode rom) (sel : SelectForce rom prev fall current) :
    current = prev ∨ current = fall := by
  obtain ⟨s,rfl,rfl,entry⟩ := sel
  rw [code s (fun b ↦ b == current)] at entry
  simp only [choose] at entry
  repeat' split at entry
  all_goals first | exact .inl (beq_iff_eq.mp entry).symm | exact .inr (beq_iff_eq.mp entry).symm

/-- Use the launch force directly on update one. On later updates
carry only the two force bytes between selector and integrator. -/
def GravityFeed (rom : ROM) (out : RAM) (y v : Nat → Int) (age : Nat) :=
  ∃ force : Nat → Byte, force 0 = out 0x709 ∧
    ∀ k < age, Integrate rom (y k) (v k) (y (k+1)) (v (k+1)) (force k).toNat ∧
      (0 < k → SelectForce rom (force (k-1)) (out 0x70a) (force k))

theorem GravityFeed.arc (tree : JumpTree rom) (code : ForceCode rom)
    (base : RiseStart rom x raw j a b cpu)
    (entry : ∀ post, run rom (.before 0xb51c) post 80 0xb450 cpu = post out)
    (floor : 116 ≤ (cpu.ram 0xce).toNat ∧ (cpu.ram 0xce).toNat ≤ 176)
    (origin : y 0 = 256*((cpu.ram 0xce).toNat : Int) + (out 0x416).toNat)
    (init : v 0 = verticalSpeed out)
    (feed : GravityFeed rom out y v age) : RiseArc rom cpu out y v age := by
  let test : LaunchTest := fun _ _ _ first later ↦ decide (first.toNat ≤ later.toNat)
  have got := launch_model tree cpu base.dry base.free base.pressed test
  have ok : initBytes test (launchClass (cpu.ram 0x700)) = true := by
    unfold test
    cases launchClass (cpu.ram 0x700) <;> decide
  rw [entry,ok] at got
  have order : (out 0x709).toNat ≤ (out 0x70a).toNat := of_decide_eq_true got
  obtain ⟨force,start,steps⟩ := feed
  refine ⟨entry,floor,origin,init,fun k h ↦ ⟨_,?_,(steps k h).1⟩⟩
  induction k with
  | zero => simp [start]
  | succ k ih =>
    have := ih (by omega)
    have sel := ((steps (k+1) h).2 (by omega)).choice code
    simp only [Nat.succ_sub_one] at sel
    simp only [Nat.succ_ne_zero,↓reduceIte]
    rcases sel with eq | eq <;> rw [eq] <;> split at this <;> omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.GravityFeed.arc
