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
inductive Path (pay : Nat → Nat → Prop) : Nat → List Nat → Nat → Prop where
  | axe : pay 8 n → Path pay 8 [8] n
  | via : Hop w v → pay w a → Path pay v ws b → Path pay w (w::ws) (a+b)

abbrev Trip := Path Pays

private theorem charge (p : Pays w n) : total (bill w) ≤ n := by
  rcases p with main | ⟨rfl,alt⟩
  · exact paid_lower main
  · exact Nat.le_trans (by decide +kernel) (paid_lower alt)

def target := [1,4,8]

def alternative (c : Nat → Nat) :=
  c 1 + min (c 3 + c 4) (min (c 4 + c 7) (c 5 + c 7)) + c 8

private def Remaining (c : Nat → Nat) (w : Nat) (ws : List Nat) (n : Nat) : Prop :=
  match w with
  | 1 => ws = target ∨ alternative c ≤ n
  | 2 | 3 => c 3 + c 4 + c 8 ≤ n
  | 4 => c 4 + c 8 ≤ n ∧ (ws = [4,8] ∨ c 4 + c 7 + c 8 ≤ n)
  | 5 => c 5 + c 7 + c 8 ≤ n
  | 6 | 7 => c 7 + c 8 ≤ n
  | 8 => ws = [8] ∧ c 8 ≤ n
  | _ => False

private theorem remaining {pay : Nat → Nat → Prop} (c : Nat → Nat)
    (lower : ∀ {i k}, pay i k → c i ≤ k) (run : Path pay w ws n) :
    Remaining c w ws n := by
  induction run with
  | axe pay => exact ⟨rfl,lower pay⟩
  | via hop pay _ ih =>
    have cost := lower pay
    cases hop with
    | one h =>
      simp at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;>
        simp [Remaining,target,alternative] at ih ⊢ <;> grind
    | four h =>
      simp at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;>
        simp [Remaining] at ih ⊢ <;> grind
    | _ => simp [Remaining] at ih ⊢ <;> omega

theorem other_bound {pay : Nat → Nat → Prop} (c : Nat → Nat)
    (lower : ∀ {i k}, pay i k → c i ≤ k) (run : Path pay 1 ws n)
    (other : ws ≠ target) : alternative c ≤ n :=
  Or.resolve_left (remaining c lower run) other

/-- No faster run can choose another world itinerary. There is no
hypothesis that a reference split is optimal or that an early arrival
is preferable to a late one with different carried state. -/
theorem detour (run : Trip 1 ws n) (other : ws ≠ target) : 17999 ≤ n :=
  other_bound (fun i => total (bill i)) charge run other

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

/-- Independent relaxation. Charge a short run in World 4, or in
5-3 and 5-4 on the early warp to World 5. Give away all of 8-4. -/
def freeCastle : Nat → List Stage
  | 4 => [flag 2800 400, ⟨700,0,542,0⟩]
  | 5 => [flag 2300 300, ⟨2150,0,0,0⟩]
  | 8 => (bill 8).take 3
  | w => bill w

def Early (w n : Nat) :=
  Paid (freeCastle w) n ∨
  (w = 1 ∧ Paid [flag 3000 400, ⟨2300,0,542+48,0⟩] n)

theorem before_castle (run : Path Early 1 ws n) (other : ws ≠ target) : 18187 ≤ n := by
  refine other_bound (fun i => total (freeCastle i)) ?_ run other
  rintro i k (p | ⟨rfl,p⟩)
  · exact paid_lower p
  · exact Nat.le_trans (by decide +kernel) (paid_lower p)

namespace Aggregate

/-- Use the longer stage lists, discard all timer charges and
allow running speed in water. Units are fifths of a frame. -/
def weight (w : Nat) : Nat :=
  let stages := if w = 8 then bill w else freeCastle w
  (stages.map fun s => 2*(s.land+s.water) + 5*s.fixed).sum

/-- Path adds nominal weights only. Actual travel and overhead can
be redistributed arbitrarily across the entire itinerary. -/
def Route (ws : List Nat) (frames discount : Nat) :=
  ∃ score pixels ticks fixed,
    Path (fun w k => weight w = k) 1 ws score ∧
    Travel 640 pixels ticks ∧ ticks + fixed ≤ frames ∧
    score ≤ 2*pixels + 5*fixed + discount

theorem lower (r : Route ws frames discount) (other : ws ≠ target) :
    89800 ≤ 5*frames + discount := by
  obtain ⟨score,pixels,ticks,fixed,path,move,time,budget⟩ := r
  have cost := other_bound weight (fun h => Nat.le_of_eq h) path other
  rw [show alternative weight = 89800 by decide +kernel] at cost
  have := travel_bound move
  omega

/-- With one more unit of discount the cheapest detour ties. -/
theorem boundary : Route [1,3,4,8] 17865 475 := by
  refine ⟨89800,32900,13160,4705,
    .via (a := 13800) (b := 76000) (.one (by decide)) (by decide)
      (.via (a := 25360) (b := 50640) .three (by decide)
        (.via (a := 11160) (b := 39480) (.four (by decide)) (by decide)
          (.axe (by decide)))),cruise (by decide),by decide,by decide⟩

/-- Remove all charges for World 7. Track one visit separately. -/
private def freeSeven (w : Nat) := if w = 7 then 0 else weight w

private theorem reprice (p : Path (fun w k => weight w = k) i ws score) :
    ∃ k, Path (fun w n => freeSeven w = n) i ws k ∧
      k + (if 7 ∈ ws then weight 7 else 0) ≤ score := by
  induction p with
  | axe pay => exact ⟨freeSeven 8,.axe rfl,by simp [freeSeven,← pay]⟩
  | @via w v a rest b hop pay _ ih =>
    obtain ⟨k,path,bound⟩ := ih
    refine ⟨freeSeven w + k,.via hop rfl path,?_⟩
    by_cases h : w = 7
    · subst w
      simp [freeSeven,← pay]
      split at bound <;> omega
    · simp [freeSeven,h,Ne.symm h,← pay]
      omega

/-- Through World 7, even 834 free fixed frames in 8-4 leave
room for a further 314 units of aggregate discount. -/
def allowance (ws : List Nat) : Nat :=
  if 7 ∈ ws then 834*5 + 314 else 474

theorem adaptive (r : Route ws frames (allowance ws)) (other : ws ≠ target) :
    17866 ≤ frames := by
  by_cases seven : 7 ∈ ws
  · obtain ⟨score,pixels,ticks,fixed,path,move,time,budget⟩ := r
    obtain ⟨k,p,h⟩ := reprice path
    have cost := other_bound freeSeven (fun h => Nat.le_of_eq h) p other
    rw [show alternative freeSeven = 63630 by decide +kernel] at cost
    rw [ite_eq_left seven, show weight 7 = 30180 by decide +kernel] at h
    rw [allowance,ite_eq_left seven] at budget
    have := travel_bound move
    omega
  · have := lower r other
    rw [allowance,ite_eq_right seven] at this
    omega

/-- On the full itinerary, discard every fixed cost and even
4,587 pixels of the nominal distance. -/
def longOrder := [1,2,3,4,5,6,7,8]

def distance (w : Nat) :=
  ((if w = 8 then bill w else freeCastle w).map fun s => s.land + s.water).sum

def Walk (ws : List Nat) (frames saved : Nat) :=
  ws = longOrder ∧ ∃ pixels, Travel 640 pixels frames ∧
    (ws.map distance).sum ≤ pixels + saved

theorem walk_lower (r : Walk ws frames saved) : 98500 ≤ 5*frames + 2*saved := by
  obtain ⟨rfl,pixels,move,dist⟩ := r
  rw [show (longOrder.map distance).sum = 49250 by decide +kernel] at dist
  have := travel_bound move
  omega

/-- One extra fifth of a frame through World 7, or one more
free pixel on the full itinerary, permits a tie in the relaxation. -/
theorem thresholds :
    Route [1,5,6,7,8] 17865 (allowance [1,5,6,7,8]+1) ∧
    Walk longOrder 17865 4588 := by
  constructor
  · refine ⟨93810,35630,14252,3613,
      .via (a := 13800) (b := 80010) (.one (by decide)) (by decide)
        (.via (a := 10350) (b := 69660) .five (by decide)
          (.via (a := 0) (b := 69660) .six (by decide)
            (.via (a := 30180) (b := 39480) .seven (by decide)
              (.axe (by decide))))),cruise (by decide),by decide,by decide⟩
  · exact ⟨rfl,44662,cruise (by decide),by decide +kernel⟩

end Aggregate
#print axioms Aggregate.thresholds
#print axioms Aggregate.adaptive
#print axioms Aggregate.walk_lower
#print axioms Aggregate.lower
#print axioms Aggregate.boundary

end Speedrun.Warps
#print axioms Speedrun.Warps.before_castle
#print axioms Speedrun.Warps.forced
#print axioms Speedrun.Warps.reference
#print axioms Speedrun.Warps.tight
