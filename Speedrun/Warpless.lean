import Speedrun.WarpRoute

namespace Speedrun.Warps

/-- Sum net movement requirements over disjoint stretches. Omit
teleports and camera snaps. All unaccounted time may be free. -/
inductive Distances : List Nat → Nat → Prop where
  | nil : Distances [] n
  | cons : Travel 640 x t → Distances xs u → t + u ≤ n → Distances (x :: xs) n

theorem Distances.bound (h : Distances xs n) : 2 * xs.sum ≤ 5 * n := by
  induction h with
  | nil => simp
  | cons move _ _ ih =>
    have := travel_bound move
    rw [List.sum_cons]
    omega

/-- In particular a warpless run can ignore the entire final world
if the first seven average at least 1600 pixels per stage. Only the
sum matters, regardless of the number of subareas or shortcuts. -/
theorem warpless (h : Distances xs n) (distance : 7 * 4 * 1600 ≤ xs.sum) :
    17920 ≤ n := by
  have := h.bound
  omega

/-- Exact cut for a tie or improvement in the aggregate relaxation. -/
theorem distance_cut (h : Distances xs n) (early : n ≤ 17865) :
    xs.sum ≤ 44662 := by
  have := h.bound
  omega

theorem distance_tight : Distances [44662] 17865 ∧ Distances [44663] 17866 :=
  ⟨.cons (t := 17865) (u := 0) (cruise (by decide)) .nil (by decide),
   .cons (t := 17866) (u := 0) (cruise (by decide)) .nil (by decide)⟩

/-- Even the subset of the early charges for 3, 7 and 8 suffices
on any itinerary visiting both intervening worlds. -/
def sparse (w : Nat) := if w ∈ [3,7,8] then freeCastle w else []

theorem through_both (run : Path (fun w => Paid (sparse w)) i ws n)
    (three : 3 ∈ ws) (seven : 7 ∈ ws) : 19105 ≤ n := by
  suffices (if 3 ∈ ws then 5929 else 0) + (if 7 ∈ ws then 6632 else 0) + 6544 ≤ n by
    simpa [three,seven] using this
  clear three seven
  induction run with
  | axe pay =>
    exact Nat.le_trans (by decide +kernel) (paid_lower pay)
  | @via w _ a _ _ _ pay _ ih =>
    have charge := paid_lower pay
    simp only [List.mem_cons]
    by_cases h : w = 3
    · subst w
      have : 5929 ≤ a := Nat.le_trans (by decide +kernel) charge
      simp only [show (7 = 3) = False by decide, false_or, true_or, ite_true]
      omega
    by_cases k : w = 7
    · subst w
      have : 6632 ≤ a := Nat.le_trans (by decide +kernel) charge
      simp only [show (3 = 7) = False by decide, false_or, true_or, ite_true]
      omega
    simp only [Ne.symm h, Ne.symm k, false_or]
    omega

end Speedrun.Warps
#print axioms Speedrun.Warps.through_both
#print axioms Speedrun.Warps.warpless
#print axioms Speedrun.Warps.distance_cut
#print axioms Speedrun.Warps.distance_tight
