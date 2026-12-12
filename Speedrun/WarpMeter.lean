import Speedrun.AreaRun
import Speedrun.WarpGate

namespace Speedrun.Warps.WarpGate
open Selector Selector.AreaCycle

theorem valid (h : Meter edge r c t) : t < 8 := by
  induction h <;> omega

/-- Project the gate subtraction and increment-column helper.
The caller supplies the unwrapped column and the credit after
scrolling, including any loss when the byte wraps. -/
def remainder (s : CPU) :=
  let b := s.ram 0x73d
  if enters s && s.ram 0x71f == 0 then (b-32).toNat else b.toNat

def dispatched (s : CPU) :=
  if enters s then AreaCycle.target (index (task (s.ram 0x71f))).toNat else 0

def columnAfter (s : CPU) (c : Nat) :=
  if dispatched s = 0x92db then c+1 else c

private theorem update (s : CPU) (m : Meter edge (s.ram 0x73d).toNat c (s.ram 0x71f).toNat)
    (next : Byte) (eq : next = if enters s then index (task (s.ram 0x71f)) else s.ram 0x71f) :
    Meter edge (remainder s) (columnAfter s c) next.toNat ∧
      (dispatched s = 0x93fc → Parsed edge c) := by
  have small := valid m
  subst next
  by_cases gate : enters s = true
  · have enough : s.ram 0x71f = 0 → ((s.ram 0x73d)-32).toNat+32 = (s.ram 0x73d).toNat := by
      intro empty
      simp [enters,empty] at gate
      exact (show ∀ b : Byte, (b-32).msb = false → (b-32).toNat+32 = b.toNat
        by decide +kernel) _ gate.2
    simp only [columnAfter,dispatched,remainder,gate,↓reduceIte,Bool.true_and]
    generalize s.ram 0x71f = b at *
    have phases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 :=
      (show ∀ x : Byte, x.toNat < 8 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨
        x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 by decide +kernel) b small
    rcases phases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [← enough rfl] at m
      exact ⟨.batch m,fun _ => ⟨_,7,.batch m,.inl rfl⟩⟩
    all_goals
      constructor
      · exact .tick m
      · first | exact fun _ => ⟨_,3,.tick m,.inr rfl⟩ | intro h; contradiction
  · simpa [columnAfter,dispatched,remainder,gate] using m

/-- Connect the ROM proof of task progression to the warp meter.
This still assumes the other helpers leave the remainder and
unwrapped column alone. -/
theorem parser_step (code : AreaWrites.Code rom objects draws)
    (parser : AreaCycle.Code rom) (run : AreaWrites.Run rom s next out)
    (m : Meter edge (s.ram 0x73d).toNat c (s.ram 0x71f).toNat) :
    Meter edge (remainder s) (columnAfter s c) next.toNat ∧
      (dispatched s = 0x93fc → Parsed edge c) := by
  have ok := valid m
  obtain ⟨e,_,h⟩ := AreaWrites.project code parser run ok
  have eq := h (fun b _ => b == next)
  rw [model parser _ _ _ ok] at eq
  apply update s m
  split at eq <;> simp_all [outcome]

end Speedrun.Warps.WarpGate
#print axioms Speedrun.Warps.WarpGate.parser_step
