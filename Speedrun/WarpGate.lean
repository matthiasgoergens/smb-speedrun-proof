import Std

namespace Speedrun.Warps.WarpGate

/-- Process two-byte objects up to the terminator, keeping only
warp commands. A page-select bit takes priority over a row-13
page assignment. The caller checks the stream ends on a boundary. -/
def scan : List Nat → Nat → List Nat
  | a :: b :: rest, page =>
    if a = 0xfd then [] else
    let next := if 128 ≤ b then (page+1)%256
                else if a%16 = 13 ∧ b < 64 then b%32 else page
    let tail := scan rest next
    if a%16 = 13 ∧ b%128 = 0x45 then (16*next+a/16) :: tail else tail
  | _, _ => []

/-- Values used for the four possible low-bit pairs of the warp
control byte. Index three reads beyond the ordinary table. -/
def table : List Nat := [4,3,2,0,36,5,36,0,8,7,6,0,0,0,39]

def destination (control pixel : Nat) :=
  if control = 0 then 0 else
  let pipe := if pixel%256 < 96 then 0 else if pixel%256 < 160 then 1 else 2
  table[4*(control%4)+pipe]?.getD 0

theorem needs_write {control : Nat} (small : control < 4) : destination control pixel ≠ 4 := by
  unfold destination
  split
  · decide
  split <;> try split
  all_goals
    have h : control = 1 ∨ control = 2 ∨ control = 3 := by omega
    rcases h with rfl|rfl|rfl <;> decide

/-- Scroll in pixels, remainder, current metatile column, task.
Allow arbitrary stalls and even lost scroll credit due to byte wrap.
The new batch pays for both columns before the first object call. -/
inductive Meter : Nat → Nat → Nat → Nat → Prop where
  | load : Meter 0 0 24 0
  | scroll (prev : Meter s r c t) (credit : u ≤ r+d) : Meter (s+d) u c t
  | batch (prev : Meter s (r+32) c 0) : Meter s r c 7
  | tick (prev : Meter s r c (t+1)) :
      Meter s r (if t%4 = 0 then c+1 else c) t

theorem paid (m : Meter s r c t) :
    r + 16*c + 16*((t+3)/4) ≤ s + 16*24 := by
  induction m with
  | load => decide
  | scroll | batch => omega
  | tick => split <;> omega

theorem aligned (m : Meter s r c t) : (c + (t+3)/4)%2 = 0 := by
  induction m with
  | load => decide
  | scroll | batch => omega
  | tick => split <;> omega

/-- The object routine can run on the first or fifth call of
a batch. The task counter is observed after the decrement. -/
def Parsed (edge col : Nat) :=
  ∃ r t, Meter edge r col t ∧ (t = 7 ∨ t = 3)

/-- The two ways to change $06D6 in normal 1-2 play. Ignore order
between parse calls, requiring only that each one fits under the
largest screen origin reached before pipe entry. -/
inductive Register (columns : List Nat) (edge : Nat) : Nat → Nat → Prop where
  | load : Register columns edge 0 0
  | bump (prev : Register columns edge n value) :
      Register columns edge (n+1) ((value+1)%256)
  | write (prev : Register columns edge n value)
      (member : col ∈ columns) (bound : s ≤ edge) (call : Parsed s col) :
      Register columns edge n 4

theorem early (reg : Register [198] edge n value) (low : edge < 2816) :
    value ≤ n := by
  induction reg with
  | load => decide
  | bump => omega
  | write prev member bound call ih =>
    obtain ⟨r,t,m,core⟩ := call
    simp at member
    have := paid m
    have := aligned m
    omega

/-- Permit three activations of the enemy that increments the
warp control byte, even though a normal run uses only one. -/
def Entry (columns : List Nat) (edge : Nat) :=
  ∃ n value pixel, Register columns edge n value ∧ n < 4 ∧ destination value pixel = 4

theorem threshold (e : Entry [198] edge) : 2816 ≤ edge := by
  obtain ⟨n,value,pixel,reg,few,dest⟩ := e
  by_cases low : edge < 2816
  · have := early reg low
    exact False.elim (needs_write (control := value) (by omega) dest)
  omega

theorem batches (n : Nat) : Meter (32*n) 0 (24+2*n) 0 := by
  induction n with
  | zero => exact .load
  | succ n ih =>
    have start : Meter (32*n+32) 0 (24+2*n) 7 :=
      .batch (.scroll ih (by decide))
    have finish := start.tick.tick.tick.tick.tick.tick.tick
    simpa [Nat.mul_succ, Nat.add_assoc] using finish

theorem exact_edge : Entry [198] 2816 := by
  refine ⟨1,4,0,.write (.bump .load) (col := 198) (s := 2816) (by simp) (by decide)
    ⟨0,7,?_,.inl rfl⟩,by decide,by decide⟩
  exact .batch (.scroll (d := 32) (batches 87) (by decide))

end Speedrun.Warps.WarpGate
#print axioms Speedrun.Warps.WarpGate.threshold
#print axioms Speedrun.Warps.WarpGate.exact_edge
