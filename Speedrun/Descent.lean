import Speedrun.OpeningJump

namespace Speedrun.World11.Descent

open Jump

/-- Once falling, the NTSC table adds at least 96 subpixels per
update until the four-pixel cap. The slow and fast classes add more. -/
def minimum : Class → Int
  | .medium => 96
  | _ => 112

def top : Class → Int
  | .medium => 150 * 256
  | _ => 153 * 256

def checkpoint : Class → Nat
  | .medium => 12
  | _ => 10

/-- Maximum displacement on the last n falling updates, counting
backwards from the final velocity v. -/
def distance (g v : Int) : Nat → Int
  | 0 => 0
  | n+1 => max 0 (v-g) + distance g (v-g) n

private theorem mono (le : v ≤ w) (n : Nat) :
    distance g v n ≤ distance g w n := by
  induction n generalizing v w with
  | zero => simp [distance]
  | succ n ih =>
    rw [distance,distance]
    have := ih (show v-g ≤ w-g by omega)
    omega

private theorem truncate (n : Nat) (small : v ≤ (n+1 : Int)*g) :
    distance g v (n+1) = distance g v n := by
  induction n generalizing v with
  | zero => simp [distance] at *; omega
  | succ n ih =>
    conv => lhs; rw [distance]
    conv => rhs; rw [distance]
    rw [ih]
    rw [Int.natCast_succ,Int.add_mul] at small
    omega

/-- A step may go up. On descent only a lower bound on the speed
update is needed, and falling faster than four pixels is allowed. -/
def Air (g y v y' v' : Int) : Prop :=
  y' = y+v ∧ (0 ≤ v → min 1024 (v+g) ≤ v')

private theorem nonneg (g w : Int) (k : Nat) : 0 ≤ distance g w k := by
  induction k generalizing w with
  | zero => simp [distance]
  | succ k ih => rw [distance]; have := ih (w-g); omega

def Safe (c : Class) (y v : Int) : Prop :=
  v < 864 → y < top c + distance (minimum c) v 9

theorem safe_start (high : y < top c) : Safe c y v := by
  have := nonneg (minimum c) v 9
  unfold Safe
  omega

theorem Safe.advance (init : Safe c y v)
    (step : Air (minimum c) y v y' v') : Safe c y' v' := by
  intro slow
  obtain ⟨move, accel⟩ := step
  have g : 96 ≤ minimum c := by cases c <;> decide
  have prev := init (by omega)
  by_cases falling : 0 ≤ v
  · have speed := accel falling
    have ext := mono (g := minimum c) (show v ≤ v' - minimum c by omega) 9
    rw [← truncate 9 (show v' ≤ (9+1 : Int)*minimum c by omega), distance]
    omega
  · have neg (g w : Int) (k : Nat) (pos : 0 ≤ g) (low : w < 0) :
        distance g w k = 0 := by
      induction k generalizing w with
      | zero => rfl
      | succ k ih => rw [distance, ih (w-g) (by omega)]; omega
    rw [neg _ _ _ (by omega) (by omega)] at prev
    have := nonneg (minimum c) v' 9
    omega

theorem Safe.speed (safe : Safe c y v) (deep : 165*256 ≤ y) : 864 ≤ v := by
  apply Int.le_of_not_gt
  intro slow
  have pos := safe slow
  have bound := mono (g := minimum c) (show v ≤ 863 by omega) 9
  have limit : top c + distance (minimum c) 863 9 ≤ 165*256 := by cases c <;> decide
  omega

theorem speed (c : Class) (y v : Nat → Int) (init : y 0 < top c)
    (steps : ∀ i < n, Air (minimum c) (y i) (v i) (y (i+1)) (v (i+1)))
    (deep : 165*256 ≤ y n) : 864 ≤ v n := by
  suffices Safe c (y n) (v n) from this.speed deep
  clear deep
  induction n with
  | zero => exact safe_start init
  | succ n ih => exact (ih (fun i hi => steps i (by omega))).advance (steps n (by omega))

/-- The tap envelope bounds even a held jump. Starting at Y ≤ 176
with the jump routine clearing the dummy, the checkpoint lies high
enough to apply the descent bound. -/
theorem apex (c : Class) (y v : Nat → Int)
    (start : y 0 ≤ 176*256) (launchSpeed : v 0 = launch c)
    (air : ∀ i < checkpoint c,
      y (i+1) ≤ y i + v i ∧ v (i+1) ≤ v i + gravity c i) :
    y (checkpoint c) < top c := by
  have bound (n : Nat) (h : n ≤ checkpoint c) :
      y n ≤ 176*256 + (envelope c n).1 ∧ v n ≤ (envelope c n).2 := by
    induction n with
    | zero => simp [envelope,launchSpeed]; omega
    | succ k ih =>
      have prev := ih (by omega)
      have step := air k h
      simp only [envelope]
      omega
  have limit : 176*256 + (envelope c (checkpoint c)).1 < top c := by cases c <;> decide
  have := bound _ (Nat.le_refl _)
  omega

/-- A contiguous sequence of deep foot checks. The prefix can start
anywhere above the class threshold, including a walk off the stairs. -/
def Band (k : Nat) : Prop :=
  ∃ (c : Class) (y v : Nat → Int) (first : Nat),
    y 0 < top c ∧
    (∀ i < first+k, Air (minimum c) (y i) (v i) (y (i+1)) (v (i+1))) ∧
    (∀ j < k, 165*256 ≤ y (first+j) ∧ y (first+j) < 176*256)

theorem at_most_three (band : Band k) : k ≤ 3 := by
  obtain ⟨c,y,v,n,init,steps,deep⟩ := band
  apply Nat.le_of_not_gt
  intro long
  have first := (deep 0 (by omega)).1
  have last := (deep 3 (by omega)).2
  have v₀ := speed (n := n) c y v init (fun i hi => steps i (by omega)) first
  have g : 96 ≤ minimum c := by cases c <;> decide
  obtain ⟨a,b⟩ := steps n (by omega)
  obtain ⟨d,e⟩ := steps (n+1) (by omega)
  obtain ⟨f,_⟩ := steps (n+2) (by omega)
  simp only [Nat.add_zero,Nat.add_assoc] at first d e f
  change y (n+2) = y (n+1) + v (n+1) at d
  change 0 ≤ v (n+1) → min 1024 (v (n+1)+minimum c) ≤ v (n+2) at e
  change y (n+3) = y (n+2) + v (n+2) at f
  omega

/-- Start at a jump from the floor or a higher surface. No
assumption about a minimum speed when the first foot check occurs. -/
theorem from_jump (c : Class) (y v : Nat → Int) (first : Nat)
    (start : y 0 ≤ 176*256) (launchSpeed : v 0 = launch c)
    (air : ∀ i < first+k, y (i+1) = y i + v i ∧
      v (i+1) ≤ v i + gravity c i ∧
      (0 ≤ v i → min 1024 (v i + minimum c) ≤ v (i+1)))
    (falling : 0 ≤ v first)
    (deep : ∀ j < k, 165*256 ≤ y (first+j) ∧ y (first+j) < 176*256) :
    Band k := by
  have late : checkpoint c ≤ first := by
    have bound (n : Nat) (h : n ≤ first) : v n ≤ (envelope c n).2 := by
      induction n with
      | zero => simp [launchSpeed,envelope]
      | succ i ih =>
        have := (air i (by omega)).2.1
        simp only [envelope]
        exact Int.le_trans this (Int.add_le_add_right (ih (by omega)) _)
    have early : (List.range (checkpoint c)).all
        (fun i => decide ((envelope c i).2 < 0)) = true := by cases c <;> decide
    apply Nat.le_of_not_gt
    intro short
    have neg := of_decide_eq_true (List.all_eq_true.mp early first (List.mem_range.mpr short))
    have := bound first (by omega)
    omega
  refine ⟨c,fun i => y (checkpoint c+i),fun i => v (checkpoint c+i),
    first-checkpoint c,?_,?_,?_⟩
  · exact apex c y v start launchSpeed (fun i hi =>
      ⟨Int.le_of_eq (air i (by omega)).1, (air i (by omega)).2.1⟩)
  · intro i hi
    have step := air (checkpoint c+i) (by omega)
    exact ⟨step.1,step.2.2⟩
  · intro j hj
    dsimp only
    rw [show checkpoint c + (first - checkpoint c + j) = first+j by omega]
    exact deep j hj

end Speedrun.World11.Descent

#print axioms Speedrun.World11.Descent.apex
#print axioms Speedrun.World11.Descent.at_most_three
#print axioms Speedrun.World11.Descent.from_jump
