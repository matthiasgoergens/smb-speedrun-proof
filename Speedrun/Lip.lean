import Std

namespace Speedrun.Warps.Lip

/-- Offset relative to $0500. Each bank has 13 rows of 16 bytes. -/
def offset (col row : Nat) := 208*(col/16) + col%16 + 16*row

theorem unique (a : i < 32) (b : j < 32) (c : y < 13) (d : z < 13)
    (eq : offset i y = offset j z) : i = j ∧ y = z := by
  unfold offset at eq
  omega

/-- Y is 1 on the first column and 0 on the second. A decorative
pipe offsets the index by four. -/
def top (enterable first : Bool) : Nat :=
  [17,16,21,20,19,18,21,20][(if enterable then 0 else 4) + first.toNat]?.getD 0

def cutoff (v : Nat) := [16,81,136,192][v/64]?.getD 0
def filtered (v : Nat) := if v < cutoff v then 0 else v

inductive Source (pipes : List Nat) : Nat → Nat → Prop where
  | pipe (start : Nat) (enterable first : Bool)
      (record : enterable = true → start ∈ pipes) :
      Source pipes (if first then start else start+1) (top enterable first)
  | other (different : v ≠ 16) : Source pipes col v

structure State where
  ram : Nat → Nat
  pending : Fin 2 → Nat × Nat

def put (s : State) (addr v : Nat) :=
  {s with ram := fun a => if a = addr then v else s.ram a}

def save (s : State) (slot : Fin 2) (addr : Nat) :=
  {s with pending := fun i => if i = slot then (addr,s.ram addr) else s.pending i}

/-- Keep one final staging value per row. Non-lip writes can hit
any address. A block object may remember an arbitrary old cell and
restore it later, even after the column was reused. -/
inductive History (pipes : List Nat) : State → Prop where
  | clear : History pipes ⟨fun _ => 0, fun _ => (0,0)⟩
  | draw (h : History pipes s) (row : Nat) (valid : row < 13)
      (src : Source pipes col v) :
      History pipes (put s (offset (col%32) row) (filtered v))
  | edit (h : History pipes s) (a v : Nat) (different : v ≠ 16) :
      History pipes (put s a v)
  | remember (h : History pipes s) (i : Fin 2) (a : Nat) :
      History pipes (save s i a)
  | restore (h : History pipes s) (i : Fin 2) :
      History pipes (put s (s.pending i).1 (s.pending i).2)

def Safe (pipes : List Nat) (a v : Nat) :=
  v = 16 → ∃ col ∈ pipes, ∃ row < 13, a = offset (col%32) row

def Valid (pipes : List Nat) (s : State) :=
  (∀ a, Safe pipes a (s.ram a)) ∧
  (∀ i, Safe pipes (s.pending i).1 (s.pending i).2)

theorem write (old : Valid pipes s) (safe : Safe pipes a v) : Valid pipes (put s a v) := by
  refine ⟨fun j => ?_,old.2⟩
  by_cases e : j = a
  · subst j
    simpa [put] using safe
  simpa [put,e] using old.1 j

theorem invariant (h : History pipes s) : Valid pipes s := by
  induction h with
  | clear => simp [Valid,Safe]
  | draw _ row valid src ih =>
    apply write ih
    intro lip
    cases src with
    | other different => unfold filtered at lip; split at lip <;> contradiction
    | pipe start enterable first record =>
      cases enterable <;> cases first <;> first
        | exact ⟨start,record rfl,row,valid,rfl⟩
        | contradiction
  | edit _ a v different ih => exact write ih (fun lip => absurd lip different)
  | remember _ i a ih =>
    refine ⟨ih.1,fun j => ?_⟩
    by_cases eq : j = i
    · simpa [save,eq] using ih.1 a
    simpa [save,eq] using ih.2 j
  | restore _ i ih => exact write ih (ih.2 i)

theorem column (h : History pipes s) (c : i < 32) (r : y < 13)
    (lip : s.ram (offset i y) = 16) : i ∈ pipes.map (·%32) := by
  obtain ⟨j,mem,z,d,eq⟩ := (invariant h).1 _ lip
  exact List.mem_map.mpr ⟨j,mem,(unique c (by omega) r d eq).1.symm⟩

end Speedrun.Warps.Lip
#print axioms Speedrun.Warps.Lip.column
