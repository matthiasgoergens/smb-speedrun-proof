import Speedrun.BonusWall

namespace Speedrun.World11.Bonus

/-- Movement before the first jump. In the entrance fall facing stays
right. Above the 255 + 304 reset range, positive speed therefore
costs at most one walking adder per tick. The first grounded update
can use the running table. Allow doubled running gain thereafter. -/
structure RunIn (x v : Nat → Int) (launch : Nat) : Prop where
  start : x 0 = 24 * 256
  rest : v 0 = 0
  landed : 34 ≤ launch
  retreat : ∀ k < 12, x (k+1) ≥ x k + 16 * ((-304 * ((k : Int)+1)) / 256)
  fall : ∀ k < 34, v (k+1) ≤ 559 ∨ v (k+1) ≤ v k + 152
  ground : ∀ k, 34 ≤ k → k < launch →
    v (k+1) ≤ 711 ∨ v (k+1) ≤ v k + (if k = 34 then 228 else 456)
  integrate : ∀ k < launch, 560 ≤ v (k+1) → x k + 16 * (v (k+1) / 256) ≤ x (k+1)

private def retreatX : Nat → Int
  | 0 => 24 * 256
  | k+1 => retreatX k + 16 * ((-304 * ((k : Int)+1)) / 256)

private def buildX (extra : Int) : Nat → Int
  | 0 => 4560
  | k+1 => buildX extra k + 16 * ((548 + extra + 152 * ((k : Int)+1)) / 256)

private def sprintX (duration : Nat) : Nat → Int
  | 0 => 0
  | k+1 => sprintX duration k +
      16 * ((6400 - 456 * ((duration : Int) - (k+1 : Nat))) / 256)

private theorem run_in_distance (p : RunIn x v n) (bonus : 0 ≤ extra)
    (required : 3892 + extra ≤ v 34) : buildX extra 22 ≤ x 34 := by
  have retreat (k : Nat) (early : k ≤ 12) : retreatX k ≤ x k := by
    induction k with
    | zero => rw [p.start]; decide
    | succ k ih =>
      have prev := ih (by omega)
      have step := p.retreat k (by omega)
      rw [retreatX]
      omega
  have need (j : Nat) (hj : j ≤ 22) : 3892 + extra - 152 * (j : Int) ≤ v (34-j) := by
    induction j with
    | zero => simpa using required
    | succ j ih =>
      have prev := ih (by omega)
      have step := p.fall (34-(j+1)) (by omega)
      rw [show 34-(j+1)+1 = 34-j by omega] at step
      omega
  have dist (j : Nat) (hj : j ≤ 22) : buildX extra j ≤ x (12+j) := by
    induction j with
    | zero =>
      have prev := retreat 12 (by decide)
      rw [show retreatX 12 = 4560 by decide] at prev
      exact prev
    | succ j ih =>
      have prev := ih (by omega)
      have speed := need (21-j) (by omega)
      rw [show 34-(21-j) = 12+j+1 by omega] at speed
      have launch := p.landed
      have step := p.integrate (12+j) (by omega) (by omega)
      rw [buildX, ← Nat.add_assoc]
      omega
  exact dist 22 (by decide)

/-- To launch rightward at speed 25 by tick 40, the necessary
acceleration alone has already carried Mario to X ≥ 37.0625. -/
theorem sprint_position (p : RunIn x v n) (early : n ≤ 40) (fast : 6400 ≤ v n) :
    37 ≤ n ∧ 9488 ≤ x n := by
  have start := p.landed
  have ceiling (k : Nat) (h : k ≤ 34) : v k ≤ 407 + 152 * (k : Int) := by
    induction k with
    | zero => rw [p.rest]; decide
    | succ k ih =>
      have prev := ih (by omega)
      have step := p.fall k (by omega)
      omega
  have back (k : Nat) (h : k ≤ n - 34) :
      6400 - 456 * (k : Int) ≤ v (n-k) := by
    induction k with
    | zero => simpa using fast
    | succ k ih =>
      have next := ih (by omega)
      have step := p.ground (n-(k+1)) (by omega) (by omega)
      rw [show n-(k+1)+1 = n-k by omega] at step
      split at step <;> omega
  have bound := ceiling 34 (by decide)
  have need := back (n-34) (by omega)
  rw [show n-(n-34) = 34 by omega] at need
  have next := back (n-35) (by omega)
  rw [show n-(n-35) = 35 by omega] at next
  have first := p.ground 34 (by decide) (by omega)
  simp at first
  have late : 37 ≤ n := by omega
  let extra := 456 * (40 - (n : Int))
  have position := run_in_distance (extra := extra) p (by unfold extra; omega)
    (by unfold extra; omega)
  have dist (k : Nat) (h : k ≤ n-34) :
      buildX extra 22 + sprintX (n-34) k ≤ x (34+k) := by
    induction k with
    | zero => simpa [sprintX] using position
    | succ k ih =>
      have prev := ih (by omega)
      have speed := back (n-(34+k+1)) (by omega)
      rw [show n-(n-(34+k+1)) = 34+k+1 by omega] at speed
      have step := p.integrate (34+k) (by omega) (by omega)
      rw [sprintX, ← Nat.add_assoc 34]
      omega
  have total := dist (n-34) (by omega)
  rw [Nat.add_sub_of_le start] at total
  have minDist : 9488 ≤ buildX extra 22 + sprintX (n-34) (n-34) := by
    unfold extra
    have : n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  exact ⟨late, by omega⟩

end Speedrun.World11.Bonus

#print axioms Speedrun.World11.Bonus.sprint_position
