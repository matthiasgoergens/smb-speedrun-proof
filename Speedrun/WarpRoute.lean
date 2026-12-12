import Speedrun.WorldCosts

namespace Speedrun.Warps

/-- Charge only Worlds 1, 3, 7 and 8. In particular both 4-1 and
4-2 may take zero frames. For 7-2 even swimming gets running speed. -/
def bill : Nat → List Stage
  | 1 => [⟨1500,0,154+136+360,400⟩, ⟨2300,0,542+48,0⟩]
  | 3 => [flag 2400 400, flag 3250 300, flag 2320 300, ⟨2150,0,154,0⟩]
  | 7 => [flag 2300 400, ⟨2900,0,542,0⟩, flag 3500 300, ⟨3200,0,154,0⟩]
  | 8 => [flag 5700 300, flag 3200 400, flag 3320 300, ⟨2300,960,154+680,0⟩]
  | _ => []

/-- The surface opening replaces the transfers by extra running. -/
def Pays (w n : Nat) :=
  Paid (bill w) n ∨
  (w = 1 ∧ Paid [flag 3000 400, ⟨2300,0,542+48,0⟩] n)

inductive Hop : Nat → Nat → Prop where
  | one : v ∈ [2,3,4,5,36] → Hop 1 v
  | two : Hop 2 3
  | three : Hop 3 4
  | four : v ∈ [5,6,7,8,36] → Hop 4 v
  | five : Hop 5 6
  | six : Hop 6 7
  | seven : Hop 7 8
  | minus : Hop 36 36

/-- A world includes all costs from its load to the next world's
load. World 1 starts at power-on. World 8 ends at axe contact. -/
inductive Trip : Nat → List Nat → Nat → Prop where
  | axe : Pays 8 n → Trip 8 [8] n
  | via : Hop w v → Pays w a → Trip v ws b → Trip w (w::ws) (a+b)

-- Closed numerical certificates, checked again after any edit to the bills.

private theorem charge (p : Pays w n) : total (bill w) ≤ n := by
  rcases p with main | ⟨rfl,alt⟩
  · exact paid_lower main
  · exact Nat.le_trans (by decide +kernel) (paid_lower alt)

def target := [1,4,8]

private def Remaining (w : Nat) (ws : List Nat) (n : Nat) : Prop :=
  match w with
  | 1 => 12070 ≤ n ∧ (ws = target ∨ 17999 ≤ n)
  | 2 | 3 => 14867 ≤ n
  | 4 => 8938 ≤ n ∧ (ws = [4,8] ∨ 15570 ≤ n)
  | 5 | 6 | 7 => 15570 ≤ n
  | 8 => ws = [8] ∧ 8938 ≤ n
  | _ => False

private theorem remaining (run : Trip w ws n) : Remaining w ws n := by
  have one : total (bill 1) = 3132 := by decide +kernel
  have three : total (bill 3) = 5929 := by decide +kernel
  have seven : total (bill 7) = 6632 := by decide +kernel
  have eight : total (bill 8) = 8938 := by decide +kernel
  induction run with
  | axe pay =>
    exact ⟨rfl,eight ▸ charge pay⟩
  | via hop pay _ ih =>
    have cost := charge pay
    cases hop with
    | one h =>
      simp at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;>
        simp [Remaining,target] at ih ⊢ <;> grind
    | four h =>
      simp at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;>
        simp [Remaining] at ih ⊢ <;> grind
    | _ => simp [Remaining] at ih ⊢ <;> omega

/-- No faster run can choose another world itinerary. There is no
hypothesis that a reference split is optimal or that an early arrival
is preferable to a late one with different carried state. -/
theorem detour (run : Trip 1 ws n) (other : ws ≠ target) : 17999 ≤ n :=
  ((remaining run).2.resolve_left other)

theorem forced (run : Trip 1 ws n) (fast : n ≤ 17865) : ws = target := by
  apply Classical.byContradiction
  intro other
  have := detour run other
  omega

/-- The actual split times fit the projection. -/
theorem reference : Trip 1 target 17865 :=
  .via (a := 3812) (b := 14053) (.one (by decide)) (.inl (paid_iff.mpr (by decide)))
    (.via (a := 3957) (b := 10096) (.four (by decide)) (.inl (paid_iff.mpr (by decide)))
      (.axe (.inl (paid_iff.mpr (by decide)))))

/-- Calibration. The lower bound for a detour is sharp in the
relaxation, and the relaxation allows much faster direct runs. -/
theorem tight : Trip 1 [1,3,4,8] 17999 ∧ Trip 1 target 12070 := by
  have last : Trip 4 [4,8] 8938 :=
    .via (a := 0) (b := 8938) (.four (by decide)) (.inl (paid_iff.mpr (by decide)))
      (.axe (.inl (paid_iff.mpr (by decide))))
  have start : Pays 1 3132 := .inl (paid_iff.mpr (by decide))
  exact ⟨.via (.one (by decide)) start
    (.via (a := 5929) .three (.inl (paid_iff.mpr (by decide))) last),
    .via (.one (by decide)) start last⟩

end Speedrun.Warps
#print axioms Speedrun.Warps.forced
#print axioms Speedrun.Warps.reference
#print axioms Speedrun.Warps.tight
