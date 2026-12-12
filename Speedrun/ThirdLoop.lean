import Speedrun.WarpMeter

namespace Speedrun.Warps.ThirdLoop
open Selector Selector.AreaCycle

/-- Track just the third checkpoint. A miss can represent any reason
for the checkpoint to remain unserviced, including no enemy sweep.
Only charge calls that actually run a parser task. -/
inductive Path (rom : ROM) (miss : Nat → Prop) : Nat → Nat → Prop where
  | load (start : c ≤ 256) (even : c % 2 = 0) : Path rom miss c 0
  | rewind (prev : Path rom miss (c+64) t) : Path rom miss c t
  | step (s : CPU) (eff : Effects) (next out : Byte)
      (prev : Path rom miss c (s.ram 0x71f).toNat)
      (run : ∀ test, cycle rom s eff test = test next out)
      (check : c = 256 → enters s = true → (s.ram 0x71f).toNat ≠ 7 →
        miss (s.ram 0x71f).toNat) :
      Path rom miss (WarpGate.columnAfter s c) next.toNat

/-- Each batch advances twice. Between those increments the cursor
is odd. The even checkpoint is first reached on task 0. -/
def Phase (miss : Nat → Prop) (c t : Nat) :=
  t < 8 ∧ (c % 2 = 1 ↔ 1 ≤ t ∧ t ≤ 4) ∧
  (c = 256 → (5 ≤ t → miss 0) ∧ (t = 5 → miss 6)) ∧
  (256 < c → miss 0 ∧ miss 6 ∧ miss 5)

private theorem move {miss : Nat → Prop} (h : Phase miss c t)
    (check : c = 256 → t ≠ 7 → miss t) :
    Phase miss (if t = 1 ∨ t = 5 then c+1 else c) (if t = 0 then 7 else t-1) := by
  obtain ⟨small,odd,here,past⟩ := h
  unfold Phase
  split <;> split
  all_goals
    refine ⟨by omega,by omega,?_,?_⟩
    · intro he
      by_cases same : c = 256
      · have := here same
        refine ⟨?_,?_⟩
        · intro high
          by_cases zero : t = 0
          · rw [← zero]
            exact check same (by omega)
          exact this.1 (by omega)
        intro five
        have six : t = 6 := by omega
        rw [← six]
        exact check same (by omega)
      exact ⟨fun _ => by omega,fun _ => by omega⟩
    · intro he
      by_cases same : c = 256
      · have tfive : t = 5 := by omega
        rw [tfive] at check
        exact ⟨(here same).1 (by omega),(here same).2 tfive,check same (by decide)⟩
      exact past (by omega)

theorem phase (code : Code rom) (path : Path rom miss c t) : Phase miss c t := by
  induction path with
  | load start even =>
    exact ⟨by decide,by omega,fun _ => ⟨fun _ => by omega,fun _ => by omega⟩,fun _ => by omega⟩
  | rewind _ ih =>
    obtain ⟨small,odd,_,past⟩ := ih
    exact ⟨small,by omega,fun he =>
      ⟨fun _ => (past (by omega)).1,fun _ => (past (by omega)).2.1⟩,fun _ => past (by omega)⟩
  | @step c s eff next out _ run check ih =>
    have eq := run (fun b _ => b == next)
    rw [model code s eff _ ih.1] at eq
    by_cases on : enters s = true
    · simp [on,outcome] at eq
      subst next
      have table : ∀ b : Byte, b.toNat < 8 →
          (index (task b)).toNat = (if b.toNat = 0 then 7 else b.toNat-1) ∧
          (AreaCycle.target (index (task b)).toNat = 0x92db ↔ b.toNat = 1 ∨ b.toNat = 5) :=
        by decide +kernel
      obtain ⟨dec,inc⟩ := table _ ih.1
      simp only [WarpGate.columnAfter,WarpGate.dispatched,on,↓reduceIte,inc]
      rw [dec]
      exact move ih (fun h => check h on)
    simp [on] at eq
    subst next
    simpa [WarpGate.columnAfter,WarpGate.dispatched,on] using ih

theorem crossing (code : Code rom) (path : Path rom miss c t) (beyond : 256 < c) :
    miss 0 ∧ miss 6 ∧ miss 5 :=
  (phase code path).2.2.2 beyond

/-- A synthetic gate with enough scroll credit and no queue block. -/
private def ready (b : Byte) : CPU :=
  ⟨fun i => if i = 0x71f then b else if i = 0x73d then 32 else 0,0,0,false,false,false⟩

private theorem tick (code : Code rom) (b : Byte) (small : b.toNat < 8)
    (prev : Path rom miss c b.toNat)
    (check : c = 256 → b.toNat ≠ 7 → miss b.toNat) :
    Path rom miss (WarpGate.columnAfter (ready b) c) (index (task b)).toNat := by
  apply Path.step (ready b) ⟨0,0,0⟩ _ (outcome b 0 ⟨0,0,0⟩).2 prev
  · intro test
    rw [model code _ _ _ small]
    have on : enters (ready b) = true := by
      simp [enters,ready]
      try decide
    rw [ite_eq_left on]
    rfl
  exact fun h _ => check h

/-- The three missing checks suffice for a crossing in the parser
relaxation. This starts before the checkpoint and visits task 7. -/
theorem boundary {miss : Nat → Prop} (code : Code rom) (a : miss 0) (b : miss 6) (d : miss 5) :
    Path rom miss 257 4 := by
  have p : Path rom miss 254 0 := .load (by decide) (by decide)
  have p7 : Path rom miss 254 7 := tick code 0 (by decide) p (by intro eq; contradiction)
  have p6 : Path rom miss 254 6 := tick code 7 (by decide) p7 (by intro eq; contradiction)
  have p5 : Path rom miss 254 5 := tick code 6 (by decide) p6 (by intro eq; contradiction)
  have p4 : Path rom miss 255 4 := tick code 5 (by decide) p5 (by intro eq; contradiction)
  have p3 : Path rom miss 255 3 := tick code 4 (by decide) p4 (by intro eq; contradiction)
  have p2 : Path rom miss 255 2 := tick code 3 (by decide) p3 (by intro eq; contradiction)
  have p1 : Path rom miss 255 1 := tick code 2 (by decide) p2 (by intro eq; contradiction)
  have q : Path rom miss 256 0 := tick code 1 (by decide) p1 (by intro eq; contradiction)
  have q7 : Path rom miss 256 7 := tick code 0 (by decide) q (fun _ _ => a)
  have q6 : Path rom miss 256 6 := tick code 7 (by decide) q7 (fun _ ne => (ne rfl).elim)
  have q5 : Path rom miss 256 5 := tick code 6 (by decide) q6 (fun _ _ => b)
  exact tick code 5 (by decide) q5 (fun _ _ => d)

#print axioms boundary
#print axioms crossing
end Speedrun.Warps.ThirdLoop
