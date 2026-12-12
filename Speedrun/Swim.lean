import Std

namespace Speedrun.Warps.Swim

structure State where
  x : Int
  v : Int
  right : Bool

/-- Upper bounds for water movement. Below speed byte 11 a turn
can reset the speed. Allow arbitrary small results and free changes
of facing after attaining 11. -/
def Step (k : Nat) (a b : State) :=
  b.x - a.x ≤ 384 ∧
  (k < 29 →
    b.x - a.x ≤ max 0 (16*(b.v/256)) ∧
    (if k = 0 then b.v ≤ 304 else
      b.v ≤ max 608 (a.v + (if a.right then 152 else 304))) ∧
    (b.right = false → a.v < 2816 → b.v ≤ 456))

instance (k : Nat) (a b : State) : Decidable (Step k a b) := by
  unfold Step
  infer_instance

def top (k : Nat) : Int :=
  if k = 0 then 0 else if k = 1 then 304
  else if k ≤ 18 then 152*((k : Int)+2)
  else 3040 + 304*((k : Int)-18)

def reach : Nat → Int
  | 0 => 56*256
  | k+1 => reach k + min 384 (16*(top (k+1)/256))

theorem advance (h : Step k a b) (prev : a.v ≤ top k)
    (face : k ≤ 17 → a.right = false → a.v ≤ 456) (early : k < 29) :
    b.v ≤ top (k+1) ∧ (k+1 ≤ 17 → b.right = false → b.v ≤ 456) := by
  obtain ⟨_,gain,reset⟩ := h.2 early
  unfold top at *
  constructor
  · cases ha : a.right <;> simp [ha] at face gain <;> split at gain <;> omega
  · exact fun k' r => reset r (by omega)

theorem bound (s : Nat → State) (n : Nat) (start : (s 0).x ≤ 56*256)
    (rest : (s 0).v ≤ 0) (run : ∀ i < n, Step i (s i) (s (i+1))) :
    (s n).x ≤ reach n ∧ (n ≤ 29 → (s n).v ≤ top n) ∧
    (n ≤ 17 → (s n).right = false → (s n).v ≤ 456) := by
  induction n with
  | zero => exact ⟨start,fun _ => rest,fun _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨x,v,f⟩ := ih (fun i h => run i (by omega))
    have step := run k (by omega)
    have cap := step.1
    rw [reach]
    by_cases h : k < 29
    · obtain ⟨a,b⟩ := advance step (v (by omega)) f h
      have := (step.2 h).1
      have pos : 0 ≤ top (k+1) := by unfold top; omega
      exact ⟨by omega,fun _ => a,b⟩
    · have big : 6144 ≤ top (k+1) := by unfold top; omega
      exact ⟨by omega,by omega,fun h => by omega⟩

theorem tail (i : Nat) : reach (29+i) = 19408 + 384*(i : Int) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [← Nat.add_assoc,reach,ih]
    unfold top
    omega

def Room (n : Nat) :=
  ∃ s : Nat → State, (s 0).x ≤ 56*256 ∧ (s 0).v ≤ 0 ∧
    (∀ i < n, Step i (s i) (s (i+1))) ∧ 1075*256 ≤ (s n).x

theorem lower (room : Room n) : 696 ≤ n := by
  obtain ⟨s,x,v,run,pipe⟩ := room
  have h := (bound s n x v run).1
  by_cases small : n < 29
  · have coarse (k : Nat) : reach k ≤ 56*256 + 384*(k : Int) := by
      induction k with
      | zero => decide
      | succ k ih => rw [reach]; omega
    have := coarse n
    omega
  have eq := tail (n-29)
  rw [show 29+(n-29) = n by omega] at eq
  omega

/-- Saturate the velocity envelope. Only facing on ticks 2–17
matters for the intermediate gains. -/
private def witness (i : Nat) : State :=
  ⟨reach i, top i, decide (2 ≤ i ∧ i ≤ 17)⟩

theorem optimal : Room 696 ∧ ∀ n, Room n → 696 ≤ n := by
  refine ⟨⟨witness,by decide,by decide,?_,?_⟩,fun _ => lower⟩
  · intro i hi
    by_cases h : i < 29
    · have check : ∀ k : Fin 29, Step k.val (witness k.val) (witness (k.val+1)) :=
        by decide +kernel
      exact check ⟨i,h⟩
    · refine ⟨?_,fun e => False.elim (h e)⟩
      simp only [witness,reach]
      omega
  · change 1075*256 ≤ reach (29+667)
    rw [tail]
    decide

end Speedrun.Warps.Swim
#print axioms Speedrun.Warps.Swim.optimal
#print axioms Speedrun.Warps.Swim.lower
