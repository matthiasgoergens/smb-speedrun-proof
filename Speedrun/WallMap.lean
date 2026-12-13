import Speedrun.WallRender
import Speedrun.RisingCoin

namespace Speedrun.Warps.Skid.Draw
open Selector

def Layout (rom : ROM) :=
  wall rom = some [82,82,82,82,0,0,0,0,0,0,194,84,84]

/-- Start with a blank column or the block-buffer writes of the renderer. Allow
unrelated stores and arbitrary clears, including collecting the coin. -/
inductive HistoryTo (rom : ROM) (last : Fin 13) : RAM → Prop
  | blank {m : RAM} (empty : ∀ i, 4 ≤ i → i ≤ last.val → m (address 29 i) = 0) :
      HistoryTo rom last m
  | drawn {m : RAM} {tiles : List Nat} (rendered : wall rom = some tiles)
      (copy : ∀ i v, tiles[i]? = some v → m (address 29 i) = BitVec.ofNat 8 v) :
      HistoryTo rom last m
  | store {m : RAM} (prev : HistoryTo rom last m) (p : Nat) (v : Byte)
      (safe : v = 0 ∨ ∀ i, 4 ≤ i → i ≤ last.val → p ≠ address 29 i) :
      HistoryTo rom last (fun j => if j = p then v else m j)
  | restore {m saved : RAM} (prev : HistoryTo rom last m) (past : HistoryTo rom last saved) (p : Nat) :
      HistoryTo rom last (fun j => if j = p then saved p else m j)

theorem HistoryTo.cell (layout : Layout rom) (trace : HistoryTo rom last m)
    (lo : 4 ≤ i) (hi : i ≤ last.val)
    (tile : [82,82,82,82,0,0,0,0,0,0,194,84,84][i]? = some v) :
    m (address 29 i) = 0 ∨ m (address 29 i) = BitVec.ofNat 8 v := by
  induction trace with
  | blank empty => exact .inl (empty i lo hi)
  | drawn rendered copy =>
    unfold Layout at layout
    rw [layout] at rendered
    cases rendered
    exact .inr (copy i v tile)
  | restore _ _ p ih saved =>
    by_cases h : address 29 i = p
    · subst p
      simpa only [↓reduceIte] using saved
    · simpa only [ite_eq_right h] using ih
  | store _ p b safe ih =>
    change (if address 29 i = p then b else _) = _ ∨ _
    by_cases h : address 29 i = p
    · exact .inl ((ite_eq_left h).trans (safe.resolve_right fun f => f i lo hi h.symm))
    · simpa only [ite_eq_right h] using ih

abbrev History (rom : ROM) := HistoryTo rom 10

theorem History.probes (layout : Layout image) (trace : History image s.ram)
    (page : s.ram 0x6d = 1) (pixel : s.ram 0x86 = BitVec.ofNat 8 (p-256))
    (index : s.ram 0xeb = 14) (height : s.ram 0xce = BitVec.ofNat 8 h)
    (foot : h = 168 → s.ram 0x67d = 0xc2 →
      ∃ t, secondFoot rom (coinEntry t p) = true) : ProbeMap rom s p h := by
  refine ⟨page,pixel,index,height,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (trace.cell layout (i := 4) (v := 0) (by decide) (by decide) rfl).elim id id
  · exact (trace.cell layout (i := 5) (v := 0) (by decide) (by decide) rfl).elim id id
  · exact (trace.cell layout (i := 6) (v := 0) (by decide) (by decide) rfl).elim id id
  · exact (trace.cell layout (i := 7) (v := 0) (by decide) (by decide) rfl).elim id id
  · exact (trace.cell layout (i := 8) (v := 0) (by decide) (by decide) rfl).elim id id
  · exact (trace.cell layout (i := 9) (v := 0) (by decide) (by decide) rfl).elim id id
  · intro bottom
    exact (trace.cell layout (i := 10) (v := 194) (by decide) (by decide) rfl).imp_right
      fun coin => ⟨coin,foot bottom coin⟩

#print axioms History.probes

end Speedrun.Warps.Skid.Draw
