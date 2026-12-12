import Speedrun.Detour

namespace Speedrun.Warps.Lookahead
open CastlePath CastlePath.Room

/-- A leg may use a larger reach on the camera test. Retain the
ordinary 303-pixel selection test for detailed movement witnesses. -/
inductive Visit (reach : Nat) : Room → Nat → Prop where
  | axe (move : Travel 640 (4804-4152) n ∨ CastleRuns.Axe n) : Visit reach final n
  | camera (record : (x,address s) ∈ (if r = pool then water else land))
      (near : x ≤ edge+reach) (progress : Detour.camera r edge n)
      (rest : Visit reach s k) (clock : n + transfer r + k ≤ ticks) : Visit reach r ticks
  | detailed (read : Selected r s edge)
      (move : (Fence r edge ∧ Work r s edge n) ∨ Bypass r s edge n)
      (rest : Visit reach s k) (clock : n + transfer r + k ≤ ticks) : Visit reach r ticks

theorem includeDetour (v : Detour.Visit r ticks) (h : 303 ≤ reach) : Visit reach r ticks := by
  induction v with
  | axe move => exact .axe move
  | pipe read move _ clock ih =>
    rcases move with travel | other
    · obtain ⟨x,mem,gate⟩ := read
      exact .camera mem (by omega) travel ih clock
    exact .detailed read other ih clock

def price (extra : Bool) : Room → Nat
  | start => if extra then 2138 else 2140
  | retry => if extra then 2036 else 2037
  | raised => if extra then 1560 else 1561
  | turn => if extra then 1212 else 1213
  | pool => if extra then 934 else 935
  | final => 261

theorem lower (v : Visit reach r ticks) (extra : Bool) (h : reach ≤ 307+extra.toNat) :
    price extra r ≤ ticks := by
  induction v with
  | axe move =>
    exact Detour.lower (.axe move)
  | @camera r x s edge n k ticks mem near travel _ clock ih =>
    have rate := travel_bound travel
    cases r <;> cases s <;> simp [land,water,address,transfer] at mem rate clock <;>
      cases extra <;> simp [price] at ih h ⊢ <;> omega
  | @detailed r s edge n k ticks read move _ clock ih =>
    have full : remaining r ≤ n + transfer r + remaining s := by
      rcases move with ⟨f,w⟩ | b
      · have := charge read f w
        omega
      exact Nat.le_of_lt (bypass_cost read b)
    cases r <;> cases s <;> cases extra <;>
      simp [price,remaining,transfer] at full ih clock ⊢ <;> omega

private def ceil (dist speed : Nat) := (2*dist + speed-1)/speed

def direct (reach : Nat) :=
  ceil (1328-reach) 5 + 170 + (ceil (752-reach) 5 + 170 +
    (ceil (576-reach) 5 + 170 + (ceil (1056-reach) 3 + 174 + 261)))

theorem witness (reach : Nat) : Visit reach start (direct reach) := by
  have last : Visit reach final 261 := .axe (.inl (cruise (by decide)))
  unfold direct
  refine .camera (x := 1328) (edge := 1328-reach) (s := raised)
    (n := ceil (1328-reach) 5) (by decide) (by omega) ?_ ?_ (Nat.le_refl _)
  · apply cruise
    simp [address,ceil]
    omega
  refine .camera (x := 2544) (edge := 2544-reach) (s := turn)
    (n := ceil (752-reach) 5) (by decide) (by omega) ?_ ?_ (Nat.le_refl _)
  · apply cruise
    simp [address,ceil]
    omega
  refine .camera (x := 3648) (edge := 3648-reach) (s := pool)
    (n := ceil (576-reach) 5) (by decide) (by omega) ?_ ?_ (Nat.le_refl _)
  · apply cruise
    simp [address,ceil]
    omega
  refine .camera (x := 1056) (edge := 1056-reach) (s := final)
    (n := ceil (1056-reach) 3) (by decide) (by omega) ?_ last (Nat.le_refl _)
  apply cruise
  simp [address,ceil]
  omega

private theorem earlier (h : a ≤ b) : direct b ≤ direct a := by
  have part (x speed : Nat) : ceil (x-b) speed ≤ ceil (x-a) speed := by
    apply Nat.div_le_div_right
    omega
  unfold direct
  have := part 1328 5
  have := part 752 5
  have := part 576 5
  have := part 1056 3
  omega

/-- Exact sensitivity for the 15,728-frame pre-castle budget.
These reverse directions use the relaxed castle witness alone. -/
theorem threshold (reach : Nat) :
    ((∀ n, Visit reach start n → 17866 < 15728+n) ↔ reach ≤ 307) ∧
    ((∀ n, Visit reach start n → 17865 < 15728+n) ↔ reach ≤ 308) := by
  constructor
  · constructor
    · intro h
      have := h _ (witness reach)
      apply Nat.le_of_not_gt
      intro larger
      have : direct reach ≤ direct 308 := earlier larger
      have : direct 308 = 2138 := by decide
      omega
    · intro h n v
      have price : 2140 ≤ n := lower v false h
      omega
  · constructor
    · intro h
      have := h _ (witness reach)
      apply Nat.le_of_not_gt
      intro larger
      have : direct reach ≤ direct 309 := earlier larger
      have : direct 309 = 2136 := by decide
      omega
    · intro h n v
      have price : 2138 ≤ n := lower v true h
      omega

open Chronology

theorem otherOrder (safe : Retry.Code rom) (markers : Tables.Valid layout)
    (code : Continue.Code rom) (ok : WorldStore.Sound step) (other : ws ≠ target)
    (run : Chronology.Model rom layout step (Visit 307 start) ws es frames losses) :
    17868 + 13*losses ≤ frames := by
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
  have castle : 2140 ≤ t := lower visit false (by decide)
  omega

#print axioms threshold
#print axioms otherOrder

open WorldThree

/-- Extend the ground scroll rule to water. Charge corrections on
forward scroll only. The camera can stop or rewind at any time. -/
def update (r : Room) (a b : Frame) :=
  a.extra ≤ b.extra ∧
  (b.edge ≤ a.edge ∨
    (b.edge : Int)*256 + b.x%256 ≤ a.edge*256 + a.x%256 +
      (if r = pool then 384 else 640) + (b.extra : Int) - a.extra)

theorem ground (land : r ≠ pool) : update r a b ↔ Step a b := by
  simp [update,Step,land]

theorem ordinary {a b : Frame} (speed : b.x - a.x ≤ if r = pool then 384 else 640)
    (scroll : (b.edge : Int) - a.edge ≤ max 0 (b.x/256 - a.x/256))
    (same : (a : Frame).extra = (b : Frame).extra) : update r a b := by
  unfold update
  split at speed <;> split <;> first | contradiction | omega

/-- Only the prefix ending when the selected record came within
range matters. Allow three pixels in corrections and arbitrary
initial and final horizontal fractions on each separate visit. -/
theorem fromFrames (read : Selected r s edge)
    (path : Runs (update r) n ⟨a,256*(address r).2,0⟩ ⟨b,edge,credit⟩)
    (budget : credit ≤ 3*256) (rest : Visit 307 s k)
    (clock : n + transfer r + k ≤ ticks) : Visit 307 r ticks := by
  have bound {u v : Frame} {i} (p : Runs (update r) i u v) :
      (v.edge : Int)*256 + v.x%256 + u.extra ≤
        u.edge*256 + u.x%256 + (if r = pool then 384 else 640)*i + v.extra := by
    induction p with
    | zero => simp
    | tick _ step ih =>
      unfold update at step
      by_cases wet : r = pool <;> simp [wet] at step ih ⊢ <;> omega
  obtain ⟨x,mem,gate⟩ := read
  refine .camera (edge := edge-4) mem (by omega) ?_ rest clock
  have h := bound path
  apply cruise
  by_cases wet : r = pool <;> simp [wet] at h ⊢ <;> omega

#print axioms fromFrames

end Speedrun.Warps.Lookahead
