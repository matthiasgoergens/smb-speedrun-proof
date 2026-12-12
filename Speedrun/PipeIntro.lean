import Speedrun.Intro

namespace Speedrun.Warps.Intro.Pipe
open World11.Transfer

/-- First rightward acceleration is doubled. Thereafter allow 152
units of force per update and cap the speed byte at 12. -/
def approach : Nat → Nat
  | 0 => 40*256
  | n+1 => approach n + 16 * min 12 ((n+2)*152/256)

theorem contact (hit : 147*256 ≤ approach n) : 153 ≤ n := by
  have mono (i j : Nat) (le : i ≤ j) : approach i ≤ approach j := by
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [approach]; omega
  have : approach 152 = 146*256+224 := by decide +kernel
  exact Nat.le_of_not_gt (fun early => by have := mono n 152 (by omega); omega)

/-- The aligned step follows the last timer reload. Allow arbitrary
fractional force at contact. The speed byte resets to 8 on each
unaligned tick but fractional carries persist. -/
def side (x force n : Nat) := x + 16*(8*n + (force + 152*n)/256)

def Cross (n : Nat) :=
  ∃ x force, 147*256 ≤ x ∧ x < 147*256+192 ∧ force < 256 ∧
    side x force n < 160*256 ∧ 160*256 ≤ side x force (n+1)

theorem align (cross : Cross n) : 22 ≤ n := by
  obtain ⟨_,_,_,hi,byte,_,hit⟩ := cross
  unfold side at hit
  omega

/-- After the last unaligned collision, DEC has already run.
Allow extra reloads but no earlier expiry. -/
def Countdown (ticks : Nat) :=
  ∃ x, 147 ≤ x ∧ x < 160 ∧ Runs (Count .across) ticks (remaining (timer .across x 0)) 0

theorem countdown_time (h : Countdown n) : 159 ≤ n := by
  obtain ⟨x,lo,hi,path⟩ := h
  have byte : timer .across x 0 = 160 := by unfold timer; simp [show x % 16 ≠ 0 by omega]
  rw [byte] at path
  have bound := path.potential (min 159 ·) (by
    intro s t edge
    rcases edge with ⟨_, h | h | ⟨_, h⟩⟩ <;> omega)
  change min 159 159 ≤ min 159 0 + n at bound
  omega

/-- The first enabled entrance call leaves Y unchanged. The next
one starts gravity at zero vertical velocity. Test the threshold
before moving on the control tick. -/
def fall (n : Nat) := 32*256 + 20*(n-1)*(n-2)

theorem falling (hit : 48*256 ≤ fall n) : 16 ≤ n := by
  have check : ∀ i : Fin 16, fall i.val < 48*256 := by decide +kernel
  exact Nat.le_of_not_gt (fun early => Nat.not_lt_of_le hit (check ⟨n,early⟩))

/-- Before task 8 the title path also skips the display at task 6. -/
def Skip (n : Nat) := after true initial n = expired

theorem skip_time (h : Skip n) : 7 ≤ n := by
  have table : ∀ i : Fin 7, after true initial i.val ≠ expired := by decide +kernel
  exact Nat.le_of_not_gt (fun lt => table ⟨n,lt⟩ h)

/-- First card entered at phase 19. Its normal final control tick
is replaced by the automatic walk. On reload task 6 skips the lives
screen in one call. The final test consumes the first control tick.
Count two separate masked loads in the enclosing warp interval. -/
def Path (elapsed : Nat) :=
  ∃ entry walk reload timerTicks setup render drop,
    Visit 19 0 (entry+1) ∧ 147*256 ≤ approach walk ∧ Cross reload ∧
    Countdown timerTicks ∧ Skip setup ∧ Control (render+1) ∧
    48*256 ≤ fall drop ∧
    entry + walk + reload + timerTicks + setup + render + drop + 1 + 2 ≤ elapsed

theorem lower (h : Path elapsed) : 542 ≤ elapsed := by
  obtain ⟨_,_,_,_,_,_,_,v,hit,push,clock,setup,render,land,time⟩ := h
  obtain ⟨_,phase,lo,hi⟩ := grid v
  have := contact hit
  have := align push
  have := countdown_time clock
  have := skip_time setup
  have := control_time render
  have := falling land
  omega

theorem reference : Path 542 := by
  refine ⟨164,153,22,159,7,18,16,
    ⟨7,12,139,19,rfl,by decide,by decide,expires.mpr (by decide),rfl,by decide⟩,
    by decide +kernel,⟨147*256+160,112,by decide,by decide,by decide,by decide,by decide⟩,
    ⟨159,by decide,by decide,countdown .across 159⟩,rfl,rfl,by decide,by decide⟩

end Speedrun.Warps.Intro.Pipe
#print axioms Speedrun.Warps.Intro.Pipe.lower
#print axioms Speedrun.Warps.Intro.Pipe.reference
