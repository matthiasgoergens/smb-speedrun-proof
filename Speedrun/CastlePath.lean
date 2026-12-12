import Speedrun.CastleTurn
import Speedrun.Swim
import Speedrun.WorldThree

namespace Speedrun.Warps.CastlePath
open CastleRuns

inductive Room where
  | start | retry | raised | turn | pool | final
  deriving DecidableEq, Repr

open Room

/-- Enemy X, area pointer without its high bit, entrance page. -/
abbrev Record := Nat × Nat × Nat

/-- World 8 enemy stream. Row 15 changes page and row 14 takes a
third byte. Keep even records behind the current entrance. -/
def scan : List Nat → Nat → List Record
  | a :: b :: rest, page =>
    if a = 255 then [] else
    let p := if b ≥ 128 then (page+1)%256 else page
    if a%16 = 14 then
      match rest with
      | [] => []
      | c :: tail =>
        let later := scan tail p
        if c/32 = 7 then (256*p+16*(a/16),b%128,c%32)::later else later
    else scan rest (if a%16 = 15 then b%64 else p)
  | _, _ => []

def land : List Record :=
  [(896,101,1),(1328,101,7),(2128,101,1),(2544,101,12),
   (3392,101,1),(3648,2,0),(4592,101,1)]

def water : List Record := [(1056,101,16)]

def address : Room → Nat × Nat
  | start => (101,0)
  | retry => (101,1)
  | raised => (101,7)
  | turn => (101,12)
  | pool => (2,0)
  | final => (101,16)

/-- A loop check at parser page 6, 11 or 16 must prevent the
camera reaching a full page before that boundary. This gives the
parser 128 pixels of extra progress beyond the ordinary trigger. -/
def Fence (r : Room) (edge : Nat) : Prop :=
  match r with
  | start | retry => edge < 1280
  | raised => edge < 2560
  | turn => edge < 3840
  | pool | final => True

/-- Any earlier record can still be selected. The right edge is
255 pixels beyond the origin and the parser can look ahead 48. -/
def Selected (r s : Room) (edge : Nat) :=
  ∃ x, (x,address s) ∈ (if r = pool then water else land) ∧ x ≤ edge+303

theorem order (h : Selected r s edge) (limit : Fence r edge) :
    s = retry ∨ (s = raised ∧ 1025 ≤ edge) ∨
    (s = turn ∧ 2241 ≤ edge ∧ r ≠ start ∧ r ≠ retry) ∨
    (s = pool ∧ 3345 ≤ edge ∧ (r = turn ∨ r = final)) ∨
    (s = final ∧ r = pool ∧ 753 ≤ edge) := by
  obtain ⟨x,mem,read⟩ := h
  by_cases swim : r = pool
  · subst r
    cases s <;> simp [water,address] at mem ⊢ <;> omega
  rw [ite_eq_right swim] at mem
  have late : 2241 ≤ edge → r ≠ start ∧ r ≠ retry := by
    cases r <;> simp [Fence] at limit ⊢ <;> omega
  have last : 3345 ≤ edge → r = turn ∨ r = final := by
    cases r <;> simp [Fence] at limit swim ⊢ <;> omega
  cases s <;> simp [land,address] at mem ⊢ <;> try omega
  · exact ⟨by omega,late (by omega)⟩
  · exact ⟨by omega,last (by omega)⟩

/-- Timing obligations apply only to edges making progress. A
return through the first pipe starts farther right at X = 312.
Give it instant full speed over the remaining 988 pixels. -/
def Work (r s : Room) (n : Nat) : Prop :=
  match r, s with
  | start, raised => Loop n
  | retry, raised => Travel 640 988 n
  | raised, turn => Clip n
  | turn, pool => CastleRuns.Turn n
  | pool, final => Swim.Room n
  | _, _ => True

def transfer (r : Room) := if r = pool then 52+122 else 48+122

def remaining : Room → Nat
  | start => 2644
  | retry => 2516
  | raised => 1950
  | turn => 1513
  | pool => 1148
  | final => 278

def next : Room → Option Room
  | start | retry => some raised
  | raised => some turn
  | turn => some pool
  | pool => some final
  | final => none

def penalty (r s : Room) := if next r = some s then 0 else 42

theorem charge (dest : Selected r s edge) (limit : Fence r edge) (work : Work r s n) :
    remaining r + penalty r s ≤ n + transfer r + remaining s := by
  rcases order dest limit with rfl | ⟨rfl,_⟩ | ⟨rfl,_,h,k⟩ |
    ⟨rfl,_,rfl|rfl⟩ | ⟨rfl,rfl,_⟩
  · cases r <;> simp [remaining,transfer,penalty,next] <;> omega
  · cases r <;> simp [Work,remaining,transfer,penalty,next] at work ⊢
    · have := loop_lower work
      omega
    · have := travel_bound work
      omega
    all_goals omega
  · cases r <;> simp [Work,remaining,transfer,penalty,next] at h k work ⊢
    · have := clip_lower work
      omega
    all_goals omega
  · have := turn_lower work
    simp [remaining,transfer,penalty,next]
    omega
  · simp [remaining,transfer,penalty,next]
  · have := Swim.lower work
    simp [remaining,transfer,penalty,next]
    omega

/-- The axe marker at column 301 has to be available before
contact. Grant a full extra page of camera lookahead. -/
inductive Journey : Room → Nat → List Room → Prop where
  | axe (landRoom : r ≠ pool) (limit : Fence r edge)
      (marker : 301*16 ≤ edge+384+256) (run : r = final → Axe n) : Journey r n [r]
  | pipe (limit : Fence r edge) (dest : Selected r s edge)
      (work : Work r s n) (rest : Journey s k rooms)
      (clock : n + transfer r + k ≤ ticks) : Journey r ticks (r::rooms)

theorem lower (j : Journey r ticks rooms) : remaining r ≤ ticks := by
  induction j with
  | axe landRoom limit marker run =>
    have := fun h => axe_lower (run h)
    rename_i r _ _
    cases r <;> simp [Fence,remaining] at limit landRoom this ⊢ <;> omega
  | pipe limit dest work _ clock ih =>
    have := charge dest limit work
    omega

def itinerary : Room → List Room
  | start => [start,raised,turn,pool,final]
  | retry => [retry,raised,turn,pool,final]
  | raised => [raised,turn,pool,final]
  | turn => [turn,pool,final]
  | pool => [pool,final]
  | final => [final]

private theorem extend (h : next r = some s) : itinerary r = r :: itinerary s := by
  cases r <;> simp [next] at h <;> subst s <;> rfl

theorem forced (j : Journey r ticks rooms) (fast : ticks < remaining r + 42) :
    rooms = itinerary r := by
  induction j with
  | axe landRoom limit marker run =>
    rename_i r _ _
    cases r <;> simp [Fence,itinerary] at limit landRoom ⊢ <;> omega
  | pipe limit dest work rest clock ih =>
    have debt := charge dest limit work
    have := lower rest
    unfold penalty at debt
    split at debt
    · rename_i forward
      rw [extend forward,ih (by omega)]
    · omega

/-- Choose the maximum camera positions seen on the reference
path. Extra elapsed time can be charged on the first transfer. -/
theorem direct (l : Loop a) (c : Clip b) (t : CastleRuns.Turn d)
    (w : Swim.Room e) (z : Axe f)
    (time : a+b+d+e+f+684 ≤ ticks) : Journey start ticks (itinerary start) := by
  have endRoom : Journey final f [final] :=
    .axe (edge := 4588) (by decide) trivial (by decide) (fun _ => z)
  have swim : Journey pool (e+174+f) [pool,final] :=
    .pipe (s := final) (n := e) (edge := 896) trivial ⟨1056,by decide,by decide⟩ w endRoom (by simp [transfer])
  have back : Journey turn (d+170+(e+174+f)) [turn,pool,final] :=
    .pipe (s := pool) (n := d) (edge := 3345) (by change 3345 < 3840; decide) ⟨3648,by decide,by decide⟩ t swim (by simp [transfer])
  have high : Journey raised (b+170+(d+170+(e+174+f))) [raised,turn,pool,final] :=
    .pipe (s := turn) (n := b) (edge := 2315) (by change 2315 < 2560; decide) ⟨2544,by decide,by decide⟩ c back (by simp [transfer])
  exact .pipe (s := raised) (n := a) (edge := 1170) (by change 1170 < 1280; decide) ⟨1328,by decide,by decide⟩ l high
    (by simp [transfer]; omega)

end Speedrun.Warps.CastlePath
#print axioms Speedrun.Warps.CastlePath.forced
#print axioms Speedrun.Warps.CastlePath.lower
