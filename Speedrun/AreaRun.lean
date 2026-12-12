import Speedrun.AreaPreserve
import Speedrun.AreaStreak

namespace Speedrun.Selector.AreaWrites
open AreaCycle

structure Code (r : ROM) (objects draws : Pages) : Prop where
  objectJump : JumpCode r 0x9664 47
  styleJump : JumpCode r 0x9743 3
  core : checked r objects false
  render : checked r draws true
  objectStart : contains objects 0x93fc = true
  drawStart : contains draws 0x88ae = true
  attrStart : contains draws 0x896a = true

/-- Observe the two RAM bytes across a full helper trace. -/
def Helper (r : ROM) (pc : Nat) (b c next out : Byte) :=
  ∃ m n, Trace r pc m n ∧ m 0x71f = b ∧ m 0x773 = c ∧ n 0x71f = next ∧ n 0x773 = out

/-- The outer parser instructions have the projection proved by
AreaCycle.model. Use traces for each helper that projection abstracts.
The zero-index column call preserves both cells, then DEC leaves zero
for the attribute renderer. Other column calls also preserve both. -/
def Run (r : ROM) (s : CPU) (next out : Byte) : Prop :=
  let b := s.ram 0x71f
  let c := s.ram 0x773
  let i := index (task b)
  if enters s then
    if i = 0 then Helper r 0x896a 0 c next out
    else if AreaCycle.target i.toNat = 0x92db then next = i ∧ out = c
    else ∃ returned, Helper r (AreaCycle.target i.toNat) (task b) c returned out ∧ next = index returned
  else next = b ∧ out = c

private theorem observed (code : Code r objects draws) (helper : Helper r pc b c next out)
    (free : c ≠ 6) (entry : pc = 0x93fc ∨ pc = 0x88ae ∨ pc = 0x896a) :
    next = b ∧ (if pc = 0x93fc then out ≠ 6 else out = 6) := by
  obtain ⟨m,n,tr,rfl,rfl,rfl,rfl⟩ := helper
  rcases entry with rfl|rfl|rfl
  · exact preserve code.core tr code.objectStart free
  · exact preserve code.render tr code.drawStart (by simp [Ready])
  · exact preserve code.render tr code.attrStart (by simp [Ready])

theorem project (code : Code r objects draws) (parser : AreaCycle.Code r)
    (run : Run r s next out) (valid : (s.ram 0x71f).toNat < 8) :
    ∃ e, permitted false e ∧ ∀ test, cycle r s e test = test next out := by
  simp only [Run] at run
  by_cases gate : enters s = true
  · have free : s.ram 0x773 ≠ 6 := by
      intro eq
      simp [enters,eq] at gate
    rw [ite_eq_left gate] at run
    split at run
    · rename_i last
      obtain ⟨a,b⟩ := observed code run free (.inr (.inr rfl))
      refine ⟨⟨0,0,out⟩,by simp [permitted],?_⟩
      intro test
      rw [model parser _ _ _ valid]
      simp [gate,outcome,last,a]
    · rename_i more
      simp at more
      by_cases col : AreaCycle.target (index (task (s.ram 0x71f))).toNat = 0x92db
      · rw [ite_eq_left col] at run
        refine ⟨⟨0,0,0⟩,by simp [permitted],?_⟩
        intro test
        rw [model parser _ _ _ valid]
        simp [gate,outcome,more,col,run.1,run.2]
      · rw [ite_eq_right col] at run
        obtain ⟨returned,helper,eq⟩ := run
        have targets (i : Nat) (ne : AreaCycle.target i ≠ 0x92db) :
            AreaCycle.target i = 0x93fc ∨ AreaCycle.target i = 0x88ae := by
          unfold AreaCycle.target at ne ⊢
          split <;> simp_all
        have entry := targets _ col
        obtain ⟨a,b⟩ := observed code helper free (entry.imp_right Or.inl)
        rw [a] at eq
        rcases entry with core|render
        · rw [ite_eq_left core] at b
          refine ⟨⟨out,0,0⟩,Or.inr b,?_⟩
          intro test
          rw [model parser _ _ _ valid]
          simp [gate,outcome,more,core,eq]
        · refine ⟨⟨0,out,0⟩,by simp [permitted],?_⟩
          intro test
          rw [model parser _ _ _ valid]
          simp [gate,outcome,more,render,eq]
  · rw [ite_eq_right gate] at run
    refine ⟨⟨0,0,0⟩,by simp [permitted],?_⟩
    intro test
    rw [model parser _ _ _ valid]
    simp [gate,run.1,run.2]

end Speedrun.Selector.AreaWrites

#print axioms Speedrun.Selector.AreaWrites.project
