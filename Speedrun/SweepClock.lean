import Speedrun.ThirdLoop

namespace Speedrun.Warps.SweepClock
open Selector Selector.AreaCycle

/-- Follow the ordinary game loop from the mode check after player
control to the first instruction after the enemy loop. The Boolean
allows either outcome of the mode comparison. Treat calls as returning
normally with X restored. X before the first LDX is immaterial.
Return the list of enemy dispatches and whether execution can continue
towards the scroll gate. Reject unknown instructions and exhaustion. -/
def walk (rom : ROM) (active : Bool) :
    Nat → Nat → Nat → Bool → Option (List Nat × Bool)
  | 0, _, _, _ => none
  | fuel+1, pc, x, zero =>
    if pc = 0xaf10 then some ([], true) else
    let arg := rom (pc+1)
    let addr := arg + 256 * rom (pc+2)
    let next := walk rom active fuel
    let branch := if arg < 128 then pc+2+arg else pc+2+arg-256
    match rom pc with
    | 0xad => if addr = 0x772 then next (pc+3) x zero else none
    | 0xc9 => if arg = 3 then next (pc+2) x zero else none
    | 0xb0 => next (if active then branch else pc+2) x zero
    | 0x60 => some ([],false)
    | 0x20 =>
      if addr = 0xc047 then
        (next (pc+3) x zero).map (fun (visits, gate) => (x::visits, gate))
      else if addr = 0xb624 ∨ addr = 0x84c3 then next (pc+3) x zero else none
    | 0xa2 => next (pc+2) arg (arg == 0)
    | 0x86 => if arg = 8 then next (pc+2) x zero else none
    | 0xe8 => next (pc+1) ((x+1)%256) ((x+1)%256 == 0)
    | 0xe0 => next (pc+2) x (x == arg)
    | 0xd0 => next (if zero then pc+2 else branch) x zero
    | _ => none

def route (rom : ROM) (active : Bool) := walk rom active 48 0xaef6 0 false

def slots := [0,1,2,3,4,5]

def Code (rom : ROM) :=
  route rom false = some ([],false) ∧ route rom true = some (slots,true)

/-- A successful object dispatch on the odd column finishes on task 3.
The supplied parser history can include rewinds and stalled gates. -/
theorem afterIssue (code : AreaCycle.Code r)
    (path : ThirdLoop.Path r (fun _ => True) 221 (s.ram 0x71f).toNat)
    (object : WarpGate.dispatched s = 0x93fc)
    (effect : ∀ test, cycle r s eff test = test next out) :
    WarpGate.columnAfter s 221 = 221 ∧ next = 3 := by
  have phase := ThirdLoop.phase code path
  have range := phase.2.1.mp (by decide)
  have tick := effect (fun b _ => b == next)
  rw [model code _ _ _ phase.1] at tick
  refine ⟨by simp [WarpGate.columnAfter,object],?_⟩
  unfold WarpGate.dispatched at object
  split at object
  next on =>
    simp only [on,↓reduceIte,outcome] at tick
    have table : ∀ b : Byte, 1 ≤ b.toNat ∧ b.toNat ≤ 4 →
        AreaCycle.target (index (task b)).toNat = 0x93fc → index (task b) = 3 :=
      by decide +kernel
    rw [table _ range object] at tick
    exact (show (3 : Byte) = next by simpa using tick).symm
  contradiction

abbrev Event := Nat × Byte × List Nat

/-- Start just after the object task. Pauses need no step. A mode
return skips both sweep and gate. After a full loop allow arbitrary
parser effects, even a jump straight to the destination. Record the
dispatches before those effects, in chronological order. -/
inductive History (r loop : ROM) (origin : Nat) :
    Nat → Byte → List Event → Prop where
  | issue (s : CPU) (eff : Effects) (next out : Byte)
      (path : ThirdLoop.Path r (fun _ => True) origin (s.ram 0x71f).toNat)
      (object : WarpGate.dispatched s = 0x93fc)
      (effect : ∀ test, cycle r s eff test = test next out) :
      History r loop origin (WarpGate.columnAfter s origin) next []
  | frame (prev : History r loop origin c t events) (active : Bool)
      (run : route loop active = some (visits,reaches))
      (skip : reaches = false → d = c ∧ u = t) :
      History r loop origin d u
        (if reaches then events ++ [(c,t,visits)] else events)

theorem first (area : AreaCycle.Code r) (code : Code loop)
    (path : History r loop 221 c t events) :
    (events = [] ∧ c = 221 ∧ t = 3) ∨ events.head? = some (221,3,slots) := by
  induction path with
  | issue s eff next out path object effect =>
    exact .inl ⟨rfl,afterIssue area path object effect⟩
  | frame prev active run skip ih =>
    cases active
    · rw [code.1] at run
      cases run
      obtain ⟨rfl,rfl⟩ := skip rfl
      exact ih
    rw [code.2] at run
    cases run
    right
    rcases ih with ⟨rfl,rfl,rfl⟩ | done
    · rfl
    simp [List.head?_append,done]

theorem deadline (area : AreaCycle.Code r) (code : Code loop)
    (path : History r loop 221 c t events) (past : 221 < c) :
    events.head? = some (221,3,slots) := by
  exact (first area code path).resolve_left (by omega)

#print axioms deadline
end Speedrun.Warps.SweepClock
