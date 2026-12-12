import Speedrun.QueueBatch

namespace Speedrun.Selector.Queue

/-- Count field calls and parser bypasses since the last primary clear.
These are event counts in the trace, not additional console state. -/
structure Counts where
  fields : Nat
  bypass : Nat

def empty : Counts := ⟨0,0⟩

def bonus (m : RAM) (age : Nat) : Nat :=
  if 0 < phase m ∧ phase m ≤ age then 7 else 0

def Valid (m : RAM) (c : Counts) : Prop :=
  (m 0x71f).toNat < 8 ∧ c.bypass ≤ 3 ∧ c.fields + c.bypass ≤ 4 ∧
  ∃ age, age + AreaCycle.remaining false (m 0x71f) ≤ 3 + c.bypass ∧
    (m 0x300).toNat ≤ 10*age + 9*c.fields + bonus m age

theorem cursor (ok : Valid m c) : (m 0x300).toNat ≤ 76 := by
  obtain ⟨_,_,_,age,_,bound⟩ := ok
  unfold bonus at bound
  split at bound <;> omega

theorem fresh (zero : m 0x300 = 0) (task : (m 0x71f).toNat < 8) :
    Valid m empty := by
  refine ⟨task,by decide,by decide,0,?_,?_⟩
  · simp [AreaCycle.remaining,empty]
    omega
  · simp [zero]

/-- Only a secondary reset carries the old cursor forward. In that
case classify all cursor updates between entries, and require one
frame-counter increment modulo eight. A primary clear makes the old
writer history irrelevant. -/
inductive Step (r : ROM) (m : RAM) (c : Counts) (n : RAM) : Counts → Prop where
  | primary (irq : CPU) (x : Byte) :
      irq.ram 0x773 ≠ 6 → (n 0x71f).toNat < 8 →
      (∀ test : Byte → Bool, QueueReset.segment r irq x (fun u => test (u 0x300)) =
        test (n 0x300)) → Step r m c n empty
  | secondary (gate irq : CPU) (x : Byte) (d f : Nat) :
      gate.ram 0x71f = m 0x71f → AreaWrites.Run r gate (n 0x71f) 6 →
      irq.ram 0x773 = 6 →
      (∀ test : Byte → Bool, QueueReset.segment r irq x (fun u => test (u 0x300)) =
        test (n 0x300)) →
      phase n = (phase m + 1) % 8 → Updates r m (irq.ram 0x300) d f → d ≤ 1 →
      c.bypass + (if gate.ram 0x773 = 6 then 1 else 0) ≤ 3 →
      c.fields + f + (c.bypass + (if gate.ram 0x773 = 6 then 1 else 0)) ≤ 4 →
      Step r m c n ⟨c.fields + f,c.bypass + (if gate.ram 0x773 = 6 then 1 else 0)⟩

private theorem paletteStep (advance : phase n = (phase m + 1) % 8) (small : age ≤ 6) :
    bonus m age + (if phase m = 0 then 7 else 0) ≤ bonus n (age+1) := by
  have hi : phase m < 8 := by
    unfold phase
    exact (show ∀ b : Byte, (mask b 7).toNat < 8 by
      unfold mask
      decide +kernel) _
  unfold bonus
  split <;> split <;> split <;> omega

theorem advance (code : Code r bg hs pcs) (ok : Valid m c) (step : Step r m c n z) :
    Valid n z := by
  cases step with
  | primary irq x other task reset =>
    have eq := reset (fun v => v == 0)
    rw [QueueReset.reset code.reset,ite_eq_right other] at eq
    apply fresh _ task
    exact beq_iff_eq.mp eq.symm
  | secondary gate irq x d f same run alt reset clock written one cap count =>
    have eq := reset (fun v => v == n 0x300)
    rw [QueueReset.reset code.reset,ite_eq_left alt] at eq
    have carry : irq.ram 0x300 = n 0x300 := beq_iff_eq.mp (eq.trans (by simp))
    have start := cursor ok
    obtain ⟨valid,limit,_,age,rank,bound⟩ := ok
    obtain ⟨_,_,helpers⟩ := code.helpers
    have startTask : (gate.ram 0x71f).toNat < 8 := by rw [same]; exact valid
    obtain ⟨_,permitted,parsed⟩ := AreaWrites.project helpers code.parser run startTask
    have h := AreaCycle.secondaryStep code.parser permitted startTask parsed
    rw [same] at h
    have growth := updates code written (by omega)
    rw [carry] at growth
    have credit := paletteStep clock (show age ≤ 6 by omega)
    refine ⟨h.1,cap,count,age+1,?_,?_⟩ <;> dsimp only <;> omega

end Speedrun.Selector.Queue

#print axioms Speedrun.Selector.Queue.advance
