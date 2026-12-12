import Speedrun.Lip

namespace Speedrun.Warps.AxeTile
open Lip

/-- Only the origin of the axe tile matters. Allow any destination,
including stale columns, and arbitrary edits of other tiles. -/
inductive History (source : Nat → Prop) : State → Prop where
  | clear : History source ⟨fun _ => 0, fun _ => (0,0)⟩
  | draw (prev : History source s) (a : Nat) (src : source v) :
      History source (put s a v)
  | edit (prev : History source s) (a : Nat) (other : v ≠ 0xc5) :
      History source (put s a v)
  | remember (prev : History source s) (i : Fin 2) (a : Nat) :
      History source (save s i a)
  | restore (prev : History source s) (i : Fin 2) :
      History source (put s (s.pending i).1 (s.pending i).2)

theorem origin (h : History source s) :
    (∀ a, s.ram a = 0xc5 → source 0xc5) ∧
    (∀ i, (s.pending i).2 = 0xc5 → source 0xc5) := by
  induction h with
  | clear => simp
  | draw _ a src ih =>
    refine ⟨fun j => ?_,ih.2⟩
    by_cases eq : j = a
    · simp only [put,eq,↓reduceIte]
      exact fun e => e ▸ src
    simpa [put,eq] using ih.1 j
  | edit _ a other ih =>
    refine ⟨fun j => ?_,ih.2⟩
    by_cases eq : j = a
    · simp [put,eq,other]
    simpa [put,eq] using ih.1 j
  | remember _ i a ih =>
    refine ⟨ih.1,fun j => ?_⟩
    by_cases eq : j = i
    · simpa [save,eq] using ih.1 a
    simpa [save,eq] using ih.2 j
  | restore _ i ih =>
    refine ⟨fun a => ?_,ih.2⟩
    simp only [put]
    split
    · exact ih.2 i
    exact ih.1 a

end Speedrun.Warps.AxeTile
#print axioms Speedrun.Warps.AxeTile.origin
