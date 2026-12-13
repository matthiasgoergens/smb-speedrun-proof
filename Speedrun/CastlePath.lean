import Speedrun.CastleTurn
import Speedrun.Swim
import Speedrun.WorldThree
import Speedrun.Mouth

namespace Speedrun.Warps.CastlePath
open CastleRuns

inductive Room where
  | start | retry | raised | turn | pool | final
  deriving DecidableEq, Repr

open Room

/-- Enemy X, area pointer without its high bit, entrance page. -/
abbrev Record := Nat × Nat × Nat

/-- Decode aligned World 8 records in order. The flag at $073B stays
set across a page selector and clears on ordinary record consumption.
Keep even transfers behind the current entrance. -/
def records : List Nat → Nat → Bool → List Record × List Nat
  | a :: b :: rest, page, latched =>
    if a = 255 then ([],[]) else
    let p := if ¬latched ∧ b ≥ 128 then (page+1)%256 else page
    let x := 256*p+16*(a/16)
    if a%16 = 14 then
      match rest with
      | [] => ([],[])
      | c :: tail =>
        let later := records tail p false
        if c/32 = 7 then ((x,b%128,c%32)::later.1,later.2) else later
    else if a%16 = 15 ∧ ¬latched ∧ b < 128 then records rest (b%64) true
    else
      let later := records rest p false
      (later.1,x::later.2)
  | _, _, _ => ([],[])

def scan (bytes : List Nat) (page : Nat) := (records bytes page false).1

def enemyPositions (bytes : List Nat) (page : Nat) := (records bytes page false).2

def land : List Record :=
  [(896,101,1),(1328,101,7),(2128,101,1),(2544,101,12),
   (3392,101,1),(3648,2,0),(4336,101,1)]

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

/-- The turnaround-room entrance is on page 12. Include every
later pipe column even if a stale buffer tile is restored. -/
def lips : List Nat := [212,228,266]

theorem bands (hit : Mouth.Contact lips x) :
    x ≤ 3244 ∨ (3396 ≤ x ∧ x ≤ 3404) ∨ 3652 ≤ x := by
  obtain ⟨tile,clean,left,right⟩ := Mouth.samples hit
  have col := clean _ left
  have diff : (x+3)/16%32 ≠ (x+12)/16%32 := by
    intro same
    rw [same,right] at left
    contradiction
  simp [lips] at col
  omega

/-- No braking assumptions for other pipes. Bound movement up
to the peak and back separately. For an earlier alias assume 96
pixels of lead at the water record. -/
def OtherMouth (edge n : Nat) :=
  ∃ peak x out back, Mouth.Contact lips x ∧ (x < 3396 ∨ 3404 < x) ∧
    x ≤ peak ∧ (x ≤ 3244 → edge+96 ≤ peak) ∧
    Travel 640 (peak-3128) out ∧ Travel 640 (peak-x) back ∧ out+back ≤ n

theorem other_mouth (h : OtherMouth edge n) (gate : 3345 ≤ edge) : 204 ≤ n := by
  obtain ⟨_,_,_,_,hit,_,_,lead,a,b,_⟩ := h
  have := bands hit
  have := travel_bound a
  have := travel_bound b
  omega

theorem far_pipe {peak x : Nat} (a : Travel 640 (peak-3128) out) (lip : 3652 ≤ x)
    (furthest : x ≤ peak) : 210 ≤ out := by
  have := travel_bound a
  omega

/-- The observed far-pipe entrance at X = 3652, row 6. -/
theorem far_replay : Selected turn pool 3537 ∧ OtherMouth 3537 268 := by
  refine ⟨⟨3648,by decide,by decide⟩,3652,3652,268,0,?_,by decide,by decide,
    by decide,cruise (by decide),cruise (by decide),by decide⟩
  have src (first : Bool) := Lip.Source.pipe (pipes := lips) 228 true first (fun _ => by decide)
  exact ⟨_,6,.draw (.draw .clear 6 (by decide) (src true)) 6 (by decide) (src false),
    by decide,by decide,by decide⟩

/-- Stop charging at the first maze rewind after entering page 12.
Allow arbitrary pipe tiles, positions and immediate entry thereafter.
The parser may be up to 24 columns ahead of the camera. We allow
three pixels per tick on average up to this checkpoint. -/
def RewoundTurn (n : Nat) :=
  ∃ col camera ticks, (col = 96 ∨ col = 176 ∨ col = 256) ∧
    216 ≤ col ∧ 16*col ≤ camera+384 ∧
    Travel 768 (camera-3072) ticks ∧ ticks ≤ n

theorem rewind_lower (h : RewoundTurn n) : 214 ≤ n := by
  obtain ⟨_,_,_,_,_,_,travel,_⟩ := h
  have := travel_bound travel
  omega

theorem rewind_boundary : RewoundTurn 214 :=
  ⟨256,3712,214,by decide,by decide,by decide,cruise (by decide),by decide⟩

/-- Negative control. Making the page-11 restart suffix available
at room entry would introduce a spurious candidate in the gap.
The independent travel and contact witnesses need not be playable. -/
theorem premature_restart :
    Selected turn pool 3345 ∧ Travel 640 (3492-3128) 146 ∧
    Mouth.Contact [196,212,250] 3492 ∧ ¬ Mouth.Contact lips 3492 := by
  refine ⟨⟨3648,by decide,by decide⟩,cruise (by decide),?_,fun hit => ?_⟩
  · have src (first : Bool) :=
      Lip.Source.pipe (pipes := [196,212,250]) 250 true first (fun _ => by decide)
    exact ⟨_,6,.draw (.draw .clear 6 (by decide) (src true)) 6 (by decide) (src false),
      by decide,by decide,by decide⟩
  · have := bands hit
    omega

/-- Enterable columns from page 7 up to the page 11 checkpoint. -/
def raisedLips : List Nat := [132,152]

theorem raised_bands (hit : Mouth.Contact raisedLips x) :
    x ≤ 2124 ∨ (2436 ≤ x ∧ x ≤ 2444) ∨ 2628 ≤ x := by
  obtain ⟨tile,clean,left,right⟩ := Mouth.samples hit
  have col := clean _ left
  have diff : (x+3)/16%32 ≠ (x+12)/16%32 := by
    intro same
    rw [same,right] at left
    contradiction
  simp [raisedLips] at col
  omega

/-- Translate page 7 entry X = 1848 to the dash origin X = 40.
The first eight dash steps leave room for nine extra pixels of
forward displacement, including any initial fractional offset. -/
theorem raised_opening {x : Nat} (p : Nat → World11.Dash.Sample)
    (start : (p 0).x ≤ 10240) (rest : (p 0).v ≤ 0)
    (steps : ∀ i < 8, World11.Dash.Step i (p i) (p (i+1)))
    (extra : (x : Int)*256 ≤ (p 8).x + (1848-40+9)*256) : x ≤ (1848+12 : Nat) := by
  have h := (World11.Dash.bound p 8 start rest steps).1
  have cap : World11.Dash.reach 8 ≤ 43*256 := by decide
  omega

/-- Before a rewind, allow earlier pipes after the destination
record is read and charge only the return distance. At or beyond
the checkpoint grant immediate entry, regardless of tile history.
Allow up to eight pixels of startup loss to count towards the
required lead. Only the actual peak contributes to the return. -/
inductive RaisedAlternative (n : Nat) : Prop where
  | other (hit : Mouth.Contact raisedLips x) (outside : x < 2436 ∨ 2444 < x)
      (loss : d ≤ 8) (lead : x ≤ 2124 → 2241+84 ≤ peak+d) (pos : x ≤ peak)
      (out : Travel 640 (peak+d-1848) a) (back : Travel 640 (peak-x) b)
      (time : a+b ≤ n) : RaisedAlternative n
  | late (camera : 2432 ≤ e) (lead : e+84 ≤ peak)
      (out : Travel 640 (peak-1848) a) (time : a ≤ n) : RaisedAlternative n

theorem raised_lower (h : RaisedAlternative n) : 268 ≤ n := by
  cases h with
  | other hit outside loss lead pos out back time =>
    have := raised_bands hit
    have := travel_bound out
    have := travel_bound back
    omega
  | late camera lead out time =>
    have := travel_bound out
    omega

theorem raised_boundary : RaisedAlternative 268 :=
  .late (e := 2432) (peak := 2516) (a := 268) (by decide) (by decide)
    (cruise (by decide)) (by decide)

/-- Timing obligations apply only to edges making progress. A
return through the first pipe starts farther right at X = 312.
Give it instant full speed over the remaining 988 pixels. -/
def Work (r s : Room) (edge n : Nat) : Prop :=
  match r, s with
  | start, raised => Loop n
  | retry, raised => Travel 640 988 n
  | raised, turn => Clip n ∨ RaisedAlternative n
  | turn, pool => CastleRuns.Turn n ∨ OtherMouth edge n ∨ RewoundTurn n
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

theorem charge (dest : Selected r s edge) (limit : Fence r edge) (work : Work r s edge n) :
    remaining r + penalty r s ≤ n + transfer r + remaining s := by
  rcases order dest limit with rfl | ⟨rfl,_⟩ | ⟨rfl,_,h,k⟩ |
    ⟨rfl,gate,rfl|rfl⟩ | ⟨rfl,rfl,_⟩
  · cases r <;> simp [remaining,transfer,penalty,next] <;> omega
  · cases r <;> simp [Work,remaining,transfer,penalty,next] at work ⊢
    · have := loop_lower work
      omega
    · have := travel_bound work
      omega
    all_goals omega
  · cases r <;> simp [Work,remaining,transfer,penalty,next] at h k work ⊢
    · rcases work with normal | alt
      · have := clip_lower normal
        omega
      · have := raised_lower alt
        omega
    all_goals omega
  · simp [remaining,transfer,penalty,next]
    rcases work with reverse | other | afterLoop
    · have := turn_lower reverse
      omega
    · have := other_mouth other gate
      omega
    · have := rewind_lower afterLoop
      omega
  · simp [remaining,transfer,penalty,next]
  · have := Swim.lower work
    simp [remaining,transfer,penalty,next]
    omega

/-- If an earlier loop fails, a runner can reach the next room
on foot. Ignore terrain. For an early pipe behind the new record
charge the return from the furthest point. -/
def highPipe (peak pipe : Nat) :=
  (2436 ≤ pipe ∨ pipe ≤ 2124) ∧ pipe ≤ peak

def cross (start peak pipe n : Nat) :=
  ∃ out back, Travel 640 (peak-start) out ∧ Travel 640 (peak-pipe) back ∧ out+back ≤ n

/-- Grant full ground speed after twelve ticks of walking speed
from the opening drop. Allow the pool record from the camera alone. -/
def opening (peak pipe n : Nat) :=
  ∃ x, Travel 384 (x-40) 12 ∧ 12 ≤ n ∧ cross x peak pipe (n-12)

inductive Bypass : Room → Room → Nat → Nat → Prop where
  | first (lead : edge+48 ≤ peak) (lip : highPipe peak pipe)
      (run : opening peak pipe n) : Bypass start turn edge n
  | again (lead : edge+48 ≤ peak) (lip : highPipe peak pipe)
      (run : cross 312 peak pipe n) : Bypass retry turn edge n
  | both (ahead : edge ≤ peak) (run : opening peak peak n) : Bypass start pool edge n
  | againBoth (ahead : edge ≤ peak) (run : Travel 640 (peak-312) n) :
      Bypass retry pool edge n
  | second {peak : Nat} (lead : edge+48 ≤ peak) (run : Run n (((peak : Int)-1848)*256)) :
      Bypass raised pool edge n

private theorem crossed (h : cross x peak pipe n) :
    2*(peak-x) + 2*(peak-pipe) ≤ 5*n := by
  obtain ⟨_,_,a,b,t⟩ := h
  have := travel_bound a
  have := travel_bound b
  omega

private theorem opened (h : opening peak pipe n) :
    2*peak + 2*(peak-pipe) + 24 ≤ 5*n + 80 := by
  obtain ⟨_,a,_,b⟩ := h
  have := travel_bound a
  have := crossed b
  omega

theorem bypass_margin (dest : Selected r s edge) (b : Bypass r s edge n) :
    remaining r + (if r = raised ∨ (r = start ∧ s = turn) then 3 else 1) ≤
      n + transfer r + remaining s := by
  obtain ⟨x,mem,time⟩ := dest
  cases b with
  | first lead lip run =>
    have := opened run
    simp [land,address,remaining,transfer,highPipe] at mem lip ⊢
    omega
  | again lead lip run =>
    have := crossed run
    simp [land,address,remaining,transfer,highPipe] at mem lip ⊢
    omega
  | both ahead run =>
    have := opened run
    simp [land,address,remaining,transfer] at mem ⊢
    omega
  | againBoth ahead run =>
    have := travel_bound run
    simp [land,address,remaining,transfer] at mem ⊢
    omega
  | second lead run =>
    have := run_bound run
    simp [land,address,remaining,transfer] at mem ⊢
    omega

theorem bypass_cost (dest : Selected r s edge) (b : Bypass r s edge n) :
    remaining r < n + transfer r + remaining s := by
  have := bypass_margin dest b
  split at this <;> omega

/-- The axe marker at column 301 has to be available before
contact. Grant a full extra page of camera lookahead. -/
inductive JourneyWith (barrier : Room → Nat → Prop) (pick : Room → Room → Nat → Prop) :
    Room → Nat → List Room → Prop where
  | axe (landRoom : r ≠ pool) (limit : r ≠ final → barrier r edge)
      (marker : 301*16 ≤ edge+384+256) (run : r = final → Axe n) :
      JourneyWith barrier pick r n [r]
  | pipe (limit : barrier r edge) (dest : pick r s edge)
      (work : Work r s edge n) (rest : JourneyWith barrier pick s k rooms)
      (clock : n + transfer r + k ≤ ticks) : JourneyWith barrier pick r ticks (r::rooms)
  | skip (dest : pick r s edge) (b : Bypass r s edge n)
      (rest : JourneyWith barrier pick s k rooms)
      (clock : n + transfer r + k ≤ ticks) : JourneyWith barrier pick r ticks (r::rooms)

abbrev Journey := JourneyWith Fence Selected

theorem JourneyWith.project (h : JourneyWith barrier pick r n rooms)
    (f : ∀ r e, barrier r e → barrier' r e)
    (g : ∀ r s e, pick r s e → pick' r s e) : JourneyWith barrier' pick' r n rooms := by
  induction h with
  | axe land limit marker run => exact .axe land (fun ne => f _ _ (limit ne)) marker run
  | pipe limit dest work _ clock ih => exact .pipe (f _ _ limit) (g _ _ _ dest) work ih clock
  | skip dest b _ clock ih => exact .skip (g _ _ _ dest) b ih clock

theorem lower (j : Journey r ticks rooms) : remaining r ≤ ticks := by
  induction j with
  | axe landRoom limit marker run =>
    have := fun h => axe_lower (run h)
    rename_i r _ _
    cases r <;> simp [remaining,Fence] at limit landRoom this ⊢ <;> omega
  | skip dest b _ clock ih =>
    have := bypass_cost dest b
    omega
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

/-- A tie leaves no spare tick at any transfer. Apply recursively
to the remaining journey. The two middle rooms must use their
ordinary timing rules even when other mouths and rewinds are free
of any braking or wall-clipping constraints. -/
theorem tight_pipe (limit : Fence r edge) (dest : Selected r s edge)
    (work : Work r s edge n) (rest : Journey s k rooms)
    (fast : n + transfer r + k ≤ remaining r) :
    next r = some s ∧ n + transfer r + k = remaining r ∧ k = remaining s ∧
    (r = raised → n = 267 ∧ ¬ RaisedAlternative n) ∧
    (r = turn → n = 195 ∧ ¬ OtherMouth edge n ∧ ¬ RewoundTurn n) := by
  have debt := charge dest limit work
  have tail := lower rest
  unfold penalty at debt
  split at debt
  · rename_i forward
    refine ⟨forward,by omega,by omega,?_,?_⟩
    · rintro rfl
      simp [next] at forward
      subst s
      simp [remaining,transfer] at fast debt tail
      exact ⟨by omega,fun h => by have := raised_lower h; omega⟩
    · rintro rfl
      simp [next] at forward
      subst s
      have gate : 3345 ≤ edge := by
        obtain ⟨_,mem,read⟩ := dest
        simp [land,address] at mem
        omega
      simp [remaining,transfer] at fast debt tail
      exact ⟨by omega,fun h => by have := other_mouth h gate; omega,
        fun h => by have := rewind_lower h; omega⟩
  · omega

theorem forced (j : Journey r ticks rooms) (fast : ticks ≤ remaining r) :
    rooms = itinerary r := by
  induction j with
  | axe landRoom limit marker run =>
    rename_i r _ _
    cases r <;> simp [itinerary,Fence] at limit landRoom ⊢ <;> omega
  | skip dest b rest clock ih =>
    have := lower rest
    have := bypass_cost dest b
    omega
  | pipe limit dest work rest clock ih =>
    obtain ⟨forward,_,tail,_⟩ := tight_pipe limit dest work rest (Nat.le_trans clock fast)
    rw [extend forward,ih (Nat.le_of_eq tail)]

/-- Choose the maximum camera positions seen on the reference
path. Extra elapsed time can be charged on the first transfer. -/
theorem direct (l : Loop a) (c : Clip b) (t : CastleRuns.Turn d)
    (w : Swim.Room e) (z : Axe f)
    (time : a+b+d+e+f+684 ≤ ticks) : Journey start ticks (itinerary start) := by
  have endRoom : Journey final f [final] :=
    .axe (edge := 4588) (by decide) (by simp) (by decide) (fun _ => z)
  have swim : Journey pool (e+174+f) [pool,final] :=
    .pipe (s := final) (n := e) (edge := 896) trivial ⟨1056,by decide,by decide⟩ w endRoom (by simp [transfer])
  have back : Journey turn (d+170+(e+174+f)) [turn,pool,final] :=
    .pipe (s := pool) (n := d) (edge := 3345) (by change 3345 < 3840; decide) ⟨3648,by decide,by decide⟩ (.inl t) swim (by simp [transfer])
  have high : Journey raised (b+170+(d+170+(e+174+f))) [raised,turn,pool,final] :=
    .pipe (s := turn) (n := b) (edge := 2315) (by change 2315 < 2560; decide) ⟨2544,by decide,by decide⟩ (.inl c) back (by simp [transfer])
  exact .pipe (s := raised) (n := a) (edge := 1170) (by change 1170 < 1280; decide) ⟨1328,by decide,by decide⟩ l high
    (by simp [transfer]; omega)

/-- Tight in the relaxation. Run straight past both loops and
enter the pool the instant the enemy record is eligible. -/
theorem shortcut : Journey start 2645 [start,pool,final] := by
  have endRoom : Journey final 278 [final] :=
    .axe (edge := 4588) (by decide) (by simp) (by decide) (fun _ => axe_ref)
  have swim : Journey pool 1148 [pool,final] :=
    .pipe (s := final) (n := 696) (edge := 896) trivial
      ⟨1056,by decide,by decide⟩ Swim.optimal.1 endRoom (by decide)
  have run : opening 3345 3345 1327 :=
    ⟨58,cruise (by decide),by decide,1315,0,cruise (by decide),cruise (by decide),by decide⟩
  exact .skip (s := pool) (n := 1327) (edge := 3345) ⟨3648,by decide,by decide⟩
    (.both (by decide) run) swim (by decide)

end Speedrun.Warps.CastlePath
#print axioms Speedrun.Warps.CastlePath.other_mouth
#print axioms Speedrun.Warps.CastlePath.shortcut
#print axioms Speedrun.Warps.CastlePath.bypass_cost
#print axioms Speedrun.Warps.CastlePath.tight_pipe
#print axioms Speedrun.Warps.CastlePath.forced
#print axioms Speedrun.Warps.CastlePath.lower
