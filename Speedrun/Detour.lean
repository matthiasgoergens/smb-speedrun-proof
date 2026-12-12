import Speedrun.Chronology
import Speedrun.CastlePath

namespace Speedrun.Warps.Detour
open CastlePath CastlePath.Room

/-- Allow all destination records in range, including ones beyond
a failed maze check. The camera starts at the room's entry page. -/
def camera (r : Room) (edge n : Nat) :=
  Travel (if r = pool then 384 else 640) (edge - 256*(address r).2) n

def price : Room → Nat
  | start => 2147
  | retry => 2045
  | raised => 1567
  | turn => 1217
  | pool => 937
  | final => 261

theorem pipeCost (read : Selected r s edge) (travel : camera r edge n) :
    price r ≤ n + transfer r + price s := by
  obtain ⟨x,mem,gate⟩ := read
  have rate := travel_bound travel
  cases r <;> cases s <;>
    simp [land,water,address,price,transfer] at mem rate ⊢ <;> omega

/-- Grant immediate access to every pipe as soon as the destination
record is in range. A leg can also use the detailed room model. -/
inductive Visit : Room → Nat → Prop where
  | axe (move : Travel 640 (4804-4152) n ∨ CastleRuns.Axe n) : Visit final n
  | pipe (read : Selected r s edge)
      (move : camera r edge n ∨ (Fence r edge ∧ Work r s edge n) ∨ Bypass r s edge n)
      (rest : Visit s k) (clock : n + transfer r + k ≤ ticks) : Visit r ticks

theorem lower (v : Visit r ticks) : price r ≤ ticks := by
  induction v with
  | axe move =>
    rcases move with h|h
    · have := travel_bound h
      simp only [price]
      omega
    · exact Nat.le_trans (by decide) (CastleRuns.axe_lower h)
  | @pipe r s edge n k ticks read move _ clock ih =>
    suffices price r ≤ n + transfer r + price s by omega
    rcases move with h|⟨f,w⟩|b
    · exact pipeCost read h
    all_goals
      have full : remaining r ≤ n + transfer r + remaining s := by
        first
        | have := charge read f w; omega
        | exact Nat.le_of_lt (bypass_cost read b)
      cases r <;> cases s <;> simp [price,remaining,transfer] at full ⊢ <;> omega

theorem includeJourney (j : Journey r ticks rooms) : Visit r ticks := by
  induction j with
  | @axe r edge n land limit marker run =>
    have last : r = final := by
      apply Classical.byContradiction
      intro h
      have := limit h
      cases r <;> simp [Fence] at this land h <;> omega
    subst r
    exact .axe (.inr (run rfl))
  | pipe f read move _ clock ih => exact .pipe read (.inr (.inl ⟨f,move⟩)) ih clock
  | skip read move _ clock ih => exact .pipe read (.inr (.inr move)) ih clock

/-- A witness in the relaxation. Every transfer uses the earliest
possible camera position for its destination record. -/
theorem boundary : Visit start 2147 := by
  have last : Visit final 261 := .axe (.inl (cruise (by decide)))
  have water : Visit pool 937 :=
    .pipe (edge := 753) (n := 502) ⟨1056,by decide,by decide⟩
      (.inl (cruise (by decide))) last (by decide)
  have third : Visit turn 1217 :=
    .pipe (edge := 3345) (n := 110) ⟨3648,by decide,by decide⟩
      (.inl (cruise (by decide))) water (by decide)
  have second : Visit raised 1567 :=
    .pipe (edge := 2241) (n := 180) ⟨2544,by decide,by decide⟩
      (.inl (cruise (by decide))) third (by decide)
  exact .pipe (edge := 1025) (n := 410) ⟨1328,by decide,by decide⟩
    (.inl (cruise (by decide))) second (by decide)

open Chronology

/-- Even with arbitrary maze bypasses on the camera-priced legs,
a detour cannot tie either axe time used in the last-input proof. -/
theorem otherOrder (safe : Retry.Code rom) (markers : Tables.Valid layout)
    (code : Continue.Code rom) (ok : WorldStore.Sound step) (other : ws ≠ target)
    (run : Chronology.Model rom layout step (Visit start) ws es frames losses) :
    17875 + 13*losses ≤ frames := by
  obtain ⟨v,a,b,k,j,p,last,rfl,_,leg,rfl⟩ := run
  have past : v.player.worlds ≠ [1,4] := by
    intro direct
    exact other (by rw [direct]; rfl)
  have h := (funded safe markers code ok p).1.2
  rw [last] at h
  simp only [reserve,ite_eq_right past] at h
  obtain ⟨n,t,visit,time⟩ := leg
  rw [ite_eq_right past] at time
  obtain ⟨paid,elapsed,rfl⟩ := time
  have finalLeg : 6544 ≤ n := paid_lower paid
  have castle : 2147 ≤ t := lower visit
  omega

#print axioms lower
#print axioms boundary
#print axioms otherOrder

end Speedrun.Warps.Detour
