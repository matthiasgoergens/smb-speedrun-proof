import Speedrun.RaisedRender
import Speedrun.Lip
import Speedrun.PadBlock

namespace Speedrun.Warps.Raised.Render
open Selector

def image (m : RAM) := addresses.map fun a => (m a).toNat + 1

/-- From the first draw of column 152 until either bank column
is recycled. Other edits are unrestricted off the monitored cells.
A restore may use any value saved at the same address during this
period. This excludes pending restores from before the draw. -/
inductive History (code : ColumnCPU.Program) (slots : Nat → Fin 6) : RAM → Prop
  | drawn (matchTiles : tiles code slots = some (image m)) : History code slots m
  | scroll (prev : History code slots m) (col row : Nat)
      (lo : 153 ≤ col) (hi : col < 183) (valid : row < 13) (v : Byte) :
      History code slots (write m (0x500 + Lip.offset (col%32) row) v)
  | edit (prev : History code slots m) (a : Nat) (other : a ∉ addresses) (v : Byte) :
      History code slots (write m a v)
  | restore (prev : History code slots m) (saved : History code slots n) (a : Nat) :
      History code slots (write m a (n a))

private theorem unchanged (h : a ∉ addresses) : image (write m a v) = image m := by
  apply List.map_congr_left
  intro i hi
  have ne : i ≠ a := by intro e; exact h (e ▸ hi)
  simp [write,ne]

theorem History.stable (trace : History code slots m) :
    tiles code slots = some (image m) := by
  induction trace with
  | drawn h => exact h
  | scroll _ col row lo hi valid v ih =>
    rw [unchanged]
    · exact ih
    · simp [addresses,Lip.offset]
      omega
  | edit _ _ h _ ih => rw [unchanged h]; exact ih
  | restore _ _ a ih saved =>
    rw [ih]
    have eq := Option.some.inj (ih.symm.trans saved)
    congr 1
    apply List.map_congr_left
    intro i hi
    by_cases e : i = a
    · subst i
      simp [image,addresses] at eq hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [write,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2]
    simp [write,e]

end Speedrun.Warps.Raised.Render
#print axioms Speedrun.Warps.Raised.Render.History.stable
