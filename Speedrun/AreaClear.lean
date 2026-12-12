import Std

namespace Speedrun.NES.AreaClear

/-- NTSC InitializeMemory at $90cc. Branch costs use the fact that
all the targets and their fall-through addresses are on page $90. -/
def branch (taken : Bool) : Nat := if taken then 3 else 2

/-- CPX, BNE, optional stack exclusion (CPY and BCS), optional
STA (zp),Y, DEY, CPY and BNE. The store costs six cycles even
when the indirect address would cross a page. -/
def iteration (page y : Nat) : Nat :=
  let skip := page == 1 && y >= 96
  2 + branch (page != 1) +
    (if page == 1 then 2 + branch skip else 0) +
    (if skip then 0 else 6) + 2 + 2 + branch (y != 0)

def bytes (page : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => iteration page n + bytes page n

theorem bytes_cost (page n : Nat) :
    bytes page n + (if n = 0 then 0 else 1) =
      if page = 1 then 21 * min n 96 + 16 * (n - 96) else 18 * n := by
  induction n with
  | zero => simp [bytes]
  | succ n ih =>
    rw [bytes]
    by_cases stack : page = 1 <;> by_cases high : 96 ≤ n <;>
      by_cases last : n = 0 <;>
      simp [iteration, stack, high, last, branch] at ih ⊢ <;> omega

/-- Y begins at $4b only on the highest page. Each inner loop
terminates at Y = $ff. Count STX $07, DEX and BPL per page. -/
def pageCost (page : Nat) : Nat :=
  3 + bytes page (if page = 7 then 76 else 256) + 2 + branch (page != 0)

def routine : Nat :=
  2 + 2 + 3 + ((List.range 8).reverse.map pageCost).sum + 6

theorem exact_cost : routine = 33660 := by
  have costs (page n : Nat) : bytes page n =
      (if page = 1 then 21 * min n 96 + 16 * (n - 96) else 18 * n) -
        (if n = 0 then 0 else 1) := by
    have := bytes_cost page n
    omega
  unfold routine pageCost
  simp only [costs]
  decide

/-- One frame at most, rounded up to a CPU cycle. The bound assumes
normal NTSC timing, one CPU cycle per three PPU clocks. -/
def period : Nat := (262 * 341 + 2) / 3

/-- With NMI disabled throughout the clear, even a clear beginning
at the first edge spans the following edge. At re-enable the following
vblank has ended as well. The caller must establish the masking and
normal frame timing. -/
theorem missed_edge (start next endBlank enable : Nat)
    (frame : next ≤ period) (blank : endBlank ≤ next + 2274)
    (masked : start + routine ≤ enable) :
    next < enable ∧ endBlank < enable := by
  rw [exact_cost] at masked
  unfold period at frame
  omega

end Speedrun.NES.AreaClear

#print axioms Speedrun.NES.AreaClear.missed_edge
