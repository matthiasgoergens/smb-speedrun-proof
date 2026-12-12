import Speedrun.EnemyCPU

namespace Speedrun.Warps.EnemyHead
open Selector

/-- The concrete interpreter has no earlier exit and reaches pc
after exactly count instructions. It needs one unit of fuel for
the final PC comparison. No abstract path is part of this input. -/
structure Observed (r : ROM) (x : Byte) (c : CPU) (count pc : Nat) (d : CPU) : Prop where
  exit : stop pc = true
  before : ∀ p, stop p = true →
    execute r (.before p) (fun _ => true) count 0xc144 c x [] = false
  atExit : ∀ post, execute r (.before pc) post (count+1) 0xc144 c x [] = post d

set_option maxHeartbeats 2000000 in
theorem Observed.unique (obs : Observed r x c count pc out)
    (run : Reaches r x fuel start c t d) : count < fuel ∧ pc = t.pc ∧ out = d := by
  obtain ⟨steps,lt,skip⟩ := run.prefixRun
  have before := obs.before t.pc run.endAt
  have after := obs.atExit (fun _ => true)
  change execute r _ _ _ start.pc _ _ _ = false at before
  change execute r _ _ _ start.pc _ _ _ = true at after
  rw [skip t.pc run.endAt] at before
  rw [skip pc obs.exit] at after
  have low : steps ≤ count := by
    apply Classical.byContradiction
    intro bad
    rw [Nat.sub_eq_zero_of_le (by omega),execute] at after
    contradiction
  have eq : steps = count := by
    apply Classical.byContradiction
    intro bad
    rw [show count-steps = count-steps-1+1 by omega,execute,ite_eq_left rfl] at before
    contradiction
  subst steps
  rw [show count+1-count = 1 by omega,execute] at after
  have hit : pc = t.pc := by
    apply Classical.byContradiction
    intro bad
    rw [ite_eq_right (by simpa using bad)] at after
    split at after <;> simp [execute,choose] at after
  refine ⟨lt,hit,?_⟩
  classical
  have h := obs.atExit (fun state => decide (state = out))
  rw [← show start.pc = 0xc144 by rfl,skip pc obs.exit,hit,
    show count+1-count = 1 by omega,execute,ite_eq_left rfl] at h
  symm
  simpa using h

/-- Every independently observed handoff from a reachable cursor
has the certified class, with the original cursor and pointer. -/
theorem observed {raw : WarpRecord.Reader}
    (cert : WarpRecord.checked (reader r ptr raw) 0 stream = true)
    (safe : WarpCursor.Safe rom base) (short : stream.length < 256)
    (prev : WarpCursor.Trace rom base (reader r ptr raw) room w col edge f i live n v)
    (obs : Observed r x c count pc out)
    (slot : x.toNat < 6) (ptrEq : pointer c.ram = ptr) (cur : (c.ram 0x739).toNat = i) :
    count < 96 ∧ Keeps c.ram out.ram ∧
    ∃ t, t.pc = pc ∧ Fits t out ∧ Path r ptr i start t ∧
      matchesRecord (reader r ptr raw i) t = true := by
  obtain ⟨t,d,path,run,ok⟩ := fromCursor cert safe short prev c slot ptrEq cur
  obtain ⟨lt,rfl,rfl⟩ := obs.unique run
  exact ⟨lt,run.keep,t,rfl,run.fit,path,ok⟩

end Speedrun.Warps.EnemyHead
#print axioms Speedrun.Warps.EnemyHead.observed
