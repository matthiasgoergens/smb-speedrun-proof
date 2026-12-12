import Speedrun.AreaClear
import Speedrun.Runs

namespace Speedrun.World11.Transfer

inductive Direction where
  | down | across
  deriving DecidableEq, Repr

open Direction

/-- ChangeAreaTimer on entry, with a zero initial byte in the bonus
room. An aligned X skips the write. The nonzero screen page table
entry is included so the page assumption is explicit. -/
def timer (d : Direction) (x leftPage : Nat) : Nat :=
  match d with
  | down => 48
  | across => if x % 16 = 0 then 0 else if leftPage = 0 then 160 else 52

def delay (byte : Nat) : Nat := if byte = 0 then 256 else byte

/-- Remaining calls after DEC and BNE, including a wrap from zero.
Zero after the decrement exits immediately. -/
def remaining (byte : Nat) : Nat := (byte + 255) % 256

theorem decrement (byte : Nat) (valid : byte < 256) :
    remaining byte + 1 = delay byte := by
  unfold remaining delay
  split <;> omega

def cost : Direction → Nat
  | down => 48
  | across => 160

theorem timer_cost (d : Direction) (x page : Nat) (localPage : d = across → page = 0) :
    cost d ≤ delay (timer d x page) ∧ delay (timer d x page) ≤ 256 := by
  cases d with
  | down => simp [cost, timer, delay]
  | across =>
    rw [localPage rfl]
    by_cases aligned : x % 16 = 0 <;> simp [cost, timer, delay, aligned]

/-- The first nonzero page would shorten an unaligned side entry. -/
example : delay (timer across 196 1) = 52 := by decide
example : delay (timer across 208 0) = 256 := by decide

/-- Positive countdown ticks to expiry. An ordinary DEC followed
by BNE is allowed on every call. Reloading the side timer can
delay expiry. The projection saturates at the required cost. -/
def Count (d : Direction) (s t : Nat) : Prop :=
  0 < s ∧ (t + 1 = s ∨ t = s ∨ (d = across ∧ t = 159))

theorem ordinary_dec (d : Direction) (byte : Nat) (valid : byte < 256) :
    Count d (delay byte) (remaining byte) := by
  have dec := decrement byte valid
  exact ⟨by omega, .inl dec⟩

theorem count_time (run : Runs (Count d) n start 0)
    (init : cost d ≤ start) : cost d ≤ n := by
  have bound := run.potential (min (cost d) ·) (by
    intro s t edge
    rcases edge with ⟨_, h | h | ⟨rfl, h⟩⟩
    · omega
    · omega
    · simp [cost,h] <;> omega)
  omega

theorem countdown (d : Direction) (n : Nat) : Runs (Count d) n n 0 := by
  have loop (k t : Nat) : Runs (Count d) k (t+k) t := by
    induction k generalizing t with
    | zero => exact .zero _
    | succ k ih =>
      rw [show t+(k+1) = t+1+k by omega]
      exact .tick (ih (t+1)) ⟨by omega,.inl rfl⟩
  simpa using loop n 0

/-- One state per enabled game update. The area clear runs across
two video frames but consumes only one enabled update. -/
inductive Area where
  | initialise
  | screen (task columns : Nat)
  | secondary
  | spawn
  | unsupported
  | falling (y v : Nat)
  | rising (y : Nat)
  | ready (y v : Nat)
  deriving DecidableEq, Repr

def Area.step (d : Direction) : Area → Area
  | .initialise => .screen 0 11
  | .screen task columns =>
    match task with
    | 4 | 6 => .screen (task+2) columns
    | 8 => if columns = 0 then .screen 9 255 else .screen 8 (columns-1)
    | 12 => .secondary
    | _ => .screen (task+1) columns
  | .secondary => .spawn
  | .spawn => if d = down then .unsupported else .rising 240
  | .unsupported => .falling (32*256) 0
  | .falling y v =>
      if y < 48*256 then .falling (y+v) (v+40) else .ready y v
  | .rising y => if y-1 < 145 then .ready ((y-1)*256) 0 else .rising (y-1)
  | .ready y v => .ready y v

def after (d : Direction) : Nat → Area
  | 0 => .initialise
  | k+1 => (after d k).step d

def areaTime : Direction → Nat
  | down => 42
  | across => 121

def endpoint : Direction → Area
  | down => .ready (48 * 256 + 104) 600
  | across => .ready (144 * 256) 0

theorem reaches (d : Direction) : after d (areaTime d) = endpoint d := by
  cases d <;> decide +kernel

def Area.done : Area → Bool
  | .ready _ _ => true
  | _ => false

set_option maxRecDepth 4096 in
private theorem first (d : Direction) :
    (List.range (areaTime d)).all (fun k => !(after d k).done) = true := by
  cases d <;> decide +kernel

theorem ready_time (d : Direction) (ready : (after d k).done = true) :
    areaTime d ≤ k := by
  apply Nat.le_of_not_gt
  intro early
  have neg := List.all_eq_true.mp (first d) k (List.mem_range.mpr early)
  simp [ready] at neg

/-- NMI is disabled from the beginning of the current handler
through the clear. An edge in this interval cannot start a new
timer update. Count at least the missed edge, allowing extra lag. -/
def Masked (stalls : Nat) : Prop :=
  ∃ start next endBlank enable : Nat,
    next ≤ NES.AreaClear.period ∧ endBlank ≤ next + 2274 ∧
    start + NES.AreaClear.routine ≤ enable ∧
    (next < enable → endBlank < enable → 1 ≤ stalls)

theorem one_stall : Masked 1 := by
  exact ⟨0,29781,32054,33660,by decide,by decide,by rw [NES.AreaClear.exact_cost]; decide,
    fun _ _ => by decide⟩

/-- The screen has not scrolled past Mario and a side probe hits
the pipe mouth in the first copy of the block buffer. -/
def SideContact (x page : Nat) : Prop :=
  256 * page ≤ x ∧ ∃ offset, (offset = 2 ∨ offset = 13) ∧
    208 ≤ x + offset ∧ x + offset < 224

theorem contact_page (hit : SideContact x page) : page = 0 ∧ 195 ≤ x ∧ x ≤ 221 := by
  obtain ⟨scroll, offset, probe, lo, hi⟩ := hit
  omega

def Leg (d : Direction) (enabled stalls : Nat) : Prop :=
  ∃ x page wait setup,
    (d = across → SideContact x page) ∧
    Runs (Count d) wait (delay (timer d x page)) 0 ∧
    (after d setup).done = true ∧ wait + setup ≤ enabled ∧ Masked stalls

theorem leg_time (leg : Leg d enabled stalls) :
    cost d + areaTime d ≤ enabled ∧ 1 ≤ stalls := by
  obtain ⟨x,page,wait,setup,localPage,run,ready,elapsed,
    start,next,blank,enable,period,length,clear,miss⟩ := leg
  have timerBound := count_time run
    (timer_cost d x page (fun h => (contact_page (localPage h)).1)).1
  have screenBound := ready_time d ready
  have edge := NES.AreaClear.missed_edge start next blank enable period length clear
  exact ⟨by omega, miss edge.1 edge.2⟩

theorem descent : Leg down 90 1 := by
  exact ⟨916,3,48,42,by simp,countdown down 48,by decide +kernel,by decide,one_stall⟩

theorem side : Leg across 281 1 := by
  exact ⟨196,0,160,121,fun _ => ⟨by decide,13,by decide,by decide,by decide⟩,
    countdown across 160,by decide +kernel,by decide,one_stall⟩

end Speedrun.World11.Transfer

#print axioms Speedrun.World11.Transfer.leg_time
