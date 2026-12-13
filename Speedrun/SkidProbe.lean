import Speedrun.Helper

namespace Speedrun.Selector.Background

/-- Trace from the head probe to the jump to ImpedePlayerMove.
The used block path avoids the block-object subroutine. All calls
in the prefix must return normally. -/
def ProbeTrace (rom : ROM) (m n : RAM) (pc : Nat := 0xdcc1) :=
  ∃ es, Path rom pc (es ++ [.transfer 0xdf4b]) ∧
    Effects rom (withHead rom (fun _ _ ↦ False)) es m n

def ProbeCode (rom : ROM) :=
  ∃ pcs subs, certificate rom pcs = true ∧ 0xdcc1 ∈ pcs ∧ 0xdcf6 ∈ pcs ∧ coverage rom subs = true

private theorem prefixQuiet (ok : Safe (es ++ [.transfer 0xdf4b])) :
    ∀ e ∈ es, quiet e = true := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.cons_append] at ok
    generalize htail : es ++ [.transfer 0xdf4b] = rest at ok
    cases ok with
    | helper h tail =>
      subst rest
      intro e mem
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact h
      · exact ih tail e inTail
    | _ => simp_all

theorem ProbeTrace.keep (code : ProbeCode rom) (trace : ProbeTrace rom m n pc)
    (entry : pc = 0xdcc1 ∨ pc = 0xdcf6) :
    coord m = coord n ∧ velocity m = velocity n := by
  obtain ⟨pcs,subs,cert,head,feet,calls⟩ := code
  have start : pc ∈ pcs := by rcases entry with rfl|rfl <;> assumption
  obtain ⟨es,path,effects⟩ := trace
  have ok := prefixQuiet (safeFrom cert start path)
  clear path
  induction effects with
  | done => exact ⟨rfl,rfl⟩
  | @step m n e es z step _ ih =>
    have allowed := ok e (by simp)
    obtain ⟨pos,vel⟩ := ih (fun a h ↦ ok a (List.mem_cons_of_mem _ h))
    rw [← pos,← vel]
    cases e with
    | pass =>
      change n = m at step
      subst n
      exact ⟨rfl,rfl⟩
    | transfer => contradiction
    | store a =>
      obtain ⟨b,rfl⟩ := step
      simp [quiet] at allowed
      simp [coord,position,velocity,write] <;> grind
    | call a =>
      have ne : a ≠ 0xdf4b := by intro eq; subst a; revert allowed; decide
      simp only [effect,ne,↓reduceIte,withHead] at step
      split at step
      · contradiction
      rename_i other
      simp only [quiet,List.contains_iff_mem,List.mem_cons] at allowed
      have mem := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp calls).1 a
        (allowed.resolve_left other)
      have eq := preserves_cell calls step (List.contains_iff_mem.mp mem)
      simp only [coord,position,velocity,eq 0x6d rfl,eq 0x86 rfl,eq 0x400 rfl,
        eq 0x57 rfl,eq 0x705 rfl,and_self]

end Speedrun.Selector.Background
#print axioms Speedrun.Selector.Background.ProbeTrace.keep
