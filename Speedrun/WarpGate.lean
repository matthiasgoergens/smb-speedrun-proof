import Std

namespace Speedrun.Warps.WarpGate

/-- Process two-byte objects up to the terminator, keeping only
lock and warp commands. A page-select bit takes priority over a row-13
page assignment. The caller checks the stream ends on a boundary. -/
inductive Command where
  | lock (column : Nat)
  | warp (column : Nat)
  deriving DecidableEq

def scan : List Nat → Nat → List Command
  | a :: b :: rest, page =>
    if a = 0xfd then [] else
    let next := if 128 ≤ b then (page+1)%256
                else if a%16 = 13 ∧ b < 64 then b%32 else page
    let tail := scan rest next
    if a%16 ≠ 13 then tail else
    match b%128 with
    | 0x45 => .warp (16*next+a/16) :: tail
    | 0x46 | 0x47 => .lock (16*next+a/16) :: tail
    | _ => tail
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

def layout : List Command := [.lock 178, .warp 198]

/-- Project the sequential object stream onto scroll locks and
warp text. Each command can be skipped or consumed once. An enemy
activation needs the lock and clears it. No flagpole in this room. -/
inductive Register (commands : List Command) (edge : Nat) :
    List Command → Bool → Nat → Prop where
  | load : Register commands edge commands false 0
  | skip (prev : Register commands edge (cmd :: rest) locked v) :
      Register commands edge rest locked v
  | toggle (prev : Register commands edge (.lock c :: rest) locked v)
      (bound : s ≤ edge) (call : Parsed s c) :
      Register commands edge rest (!locked) v
  | bump (prev : Register commands edge rest true v) :
      Register commands edge rest false ((v+1)%256)
  | write (prev : Register commands edge (.warp c :: rest) locked v)
      (bound : s ≤ edge) (call : Parsed s c) :
      Register commands edge rest (!locked) 4

theorem early (reg : Register layout edge rest locked v) (low : edge < 2816) :
    List.Sublist rest layout ∧ v + locked.toNat + rest.length ≤ 2 := by
  induction reg with
  | load => exact ⟨.refl _,by decide⟩
  | skip prev ih =>
    exact ⟨.trans (List.sublist_cons_self _ _) ih.1,by simp at ih; omega⟩
  | @toggle c rest lock v s prev bound call ih =>
    refine ⟨.trans (List.sublist_cons_self _ _) ih.1,?_⟩
    cases lock <;> simp at ih ⊢ <;> omega
  | bump prev ih =>
    exact ⟨ih.1,by simp at ih ⊢; omega⟩
  | @write c rest locked v s prev bound call ih =>
    have member := ih.1.subset (List.mem_cons_self (a := Command.warp c) (l := rest))
    simp [layout] at member
    obtain ⟨r,t,m,core⟩ := call
    have := paid m
    have := aligned m
    omega

def Entry (commands : List Command) (edge : Nat) :=
  ∃ rest locked value pixel, Register commands edge rest locked value ∧
    destination value pixel = 4

theorem threshold (e : Entry layout edge) : 2816 ≤ edge := by
  obtain ⟨rest,locked,value,pixel,reg,dest⟩ := e
  by_cases low : edge < 2816
  · have := (early reg low).2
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

theorem exact_edge : Entry layout 2816 := by
  have toggle : Parsed 2496 178 := by
    exact ⟨0,7,.batch (.scroll (d := 32) (batches 77) (by decide)),.inl rfl⟩
  have text : Parsed 2816 198 := by
    exact ⟨0,7,.batch (.scroll (d := 32) (batches 87) (by decide)),.inl rfl⟩
  exact ⟨[],true,4,44,.write (.bump (.toggle .load (by decide) toggle)) (by decide) text,
    by decide⟩

end Speedrun.Warps.WarpGate
#print axioms Speedrun.Warps.WarpGate.threshold
#print axioms Speedrun.Warps.WarpGate.exact_edge
