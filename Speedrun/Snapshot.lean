import Speedrun.LateWorlds

namespace Speedrun.Warps.Snapshot
open WarpGate

structure Row where
  edge : Nat
  rem : Nat
  col : Nat
  task : Nat
  fraction : Nat
  extra : Nat
  deriving DecidableEq, Repr

def Row.frame (s : Row) : WorldThree.Frame := ⟨s.fraction,s.edge,s.extra⟩

/-- Once the batch debit has been observed, task 8 already owns
the same columns as task 7. No object is claimed until 7 or 3. -/
def Row.phase (s : Row) := min s.task 7

def Row.ok (s : Row) := Meter s.edge s.rem s.col s.phase

def Forward (a b : Row) :=
  a.edge ≤ b.edge ∧
    ((a.phase = b.phase ∧ b.col = a.col ∧ b.rem + a.edge ≤ a.rem + b.edge) ∨
     (a.phase = 0 ∧ b.phase = 7 ∧ b.col = a.col ∧ b.rem + 32 + a.edge ≤ a.rem + b.edge) ∨
     (a.phase = b.phase+1 ∧ b.col = (if b.phase%4 = 0 then a.col+1 else a.col) ∧
       b.rem + a.edge ≤ a.rem + b.edge))

/-- A snapshot can include ordinary scrolling followed by the
four-page castle rewind. Restore the pre-rewind coordinates to
check the parser step and use net movement for the camera bound. -/
def undo (b : Row) := {b with edge := b.edge+1024, col := b.col+64}

def Scroll (a b : Row) :=
  Forward a b ∨ (b.edge < a.edge ∧ Forward a (undo b))

def check (a b : Row) : Bool :=
  decide (Scroll a b ∧ WorldThree.Step a.frame b.frame) (self := by
    unfold Scroll Forward WorldThree.Step
    infer_instance)

private theorem forward (h : a.ok) (s : Forward a b) : b.ok := by
  unfold Row.ok at *
  obtain ⟨forward,move⟩ := s
  have scroll {u : Nat} (paid : u + a.edge ≤ a.rem + b.edge) :
      Meter b.edge u a.col a.phase := by
    have m := Meter.scroll (d := b.edge - a.edge) (u := u) h (by omega)
    rwa [Nat.add_sub_of_le forward] at m
  rcases move with ⟨phase,col,credit⟩ | ⟨first,last,col,credit⟩ | ⟨phase,col,credit⟩
  · rw [← phase,col]
    exact scroll credit
  · have m := scroll credit
    rw [first] at m
    rw [last,col]
    exact .batch m
  · have m := scroll credit
    rw [phase] at m
    rw [col]
    exact .tick m

theorem preserve (h : a.ok) (s : Scroll a b) : b.ok := by
  rcases s with step | ⟨_,step⟩
  · exact forward h step
  exact Meter.rewind (n := 4) (forward h step)

def start (x : Nat) : Row := ⟨0,0,24,0,x,0⟩

theorem sound (path : Runs (fun a b => check a b = true) n (start x) s) :
    (s.task = 7 ∨ s.task = 3 → Parsed s.edge s.col) ∧
    WorldThree.Track s.edge n s.extra := by
  have both : s.ok ∧ Runs WorldThree.Step n (start x).frame s.frame := by
    generalize h : start x = a at path ⊢
    induction path with
    | zero => cases h; exact ⟨.load,.zero _⟩
    | tick _ step ih =>
      obtain ⟨ok,run⟩ := ih h
      unfold check Scroll Forward WorldThree.Step at step
      obtain ⟨meter,move⟩ := @of_decide_eq_true _ _ step
      exact ⟨preserve ok meter,.tick run move⟩
  exact ⟨fun task => ⟨_,_,both.1,by unfold Row.phase; omega⟩,_,_,both.2⟩

-- The same three-pixel movement can end at the debit or at the
-- first task. Both snapshots reject a missing debit.
example :
    let a : Row := ⟨349,29,44,0,128,0⟩
    let b : Row := ⟨352,0,44,8,0,0⟩
    let c : Row := ⟨352,0,44,7,0,0⟩
    check a b ∧ check b c ∧ check a c ∧
    ¬check a {b with rem := 32} ∧ ¬check a {c with rem := 32} := by decide

example :
    let a : Row := ⟨1169,17,96,0,0,0⟩
    let b : Row := ⟨148,20,32,0,0,0⟩
    check a b ∧ ¬check a {b with col := 33} ∧ ¬check a {b with rem := 21} := by decide

end Speedrun.Warps.Snapshot
#print axioms Speedrun.Warps.Snapshot.sound
