import Std

namespace Speedrun.Warps.CastleMeter

/-- A parser history ends at a camera pixel, unwrapped column,
scroll remainder, pending task and outstanding delay in pixels.
A batch spends 32 pixels on eight calls, advancing one column
on each of tasks 5 and 1. The caller supplies the conditions
under which those two calls can leave the current column. -/
inductive History (allow : Nat → Nat → Prop) (limit budget : Nat) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | load (start : c ≤ limit) (aligned : e+384 = 16*c) : History allow limit budget e c 0 0 0
  | rewind (prev : History allow limit budget (e+1024) (c+64) r t b) :
      History allow limit budget e c r t b
  | stall (prev : History allow limit budget e c r t b) (cap : b+d ≤ budget) :
      History allow limit budget (e+d) c (r+d) t (b+d)
  | idle (prev : History allow limit budget e c r 0 b) (low : r+d < 32) :
      History allow limit budget (e+d) c (r+d) 0 0
  | batch (prev : History allow limit budget e c r 0 b) (rate : d ≤ 4) (ready : 32 ≤ r+d) :
      History allow limit budget (e+d) c (r+d-32) 7 (b+d-4)
  | tick (prev : History allow limit budget e c r (t+1) b) (rate : d ≤ 4)
      (gate : t%4 = 0 → allow c (t+1)) :
      History allow limit budget (e+d) (if t%4 = 0 then c+1 else c) (r+d) t (b+d-4)

theorem balance (h : History allow limit budget e c r t b) :
    e+384 = 16*c + r + 16*((t+3)/4) ∧ t < 8 ∧ r+4*t ≤ 31+b ∧ b ≤ budget := by
  induction h with
  | load | rewind | stall | idle | batch => omega
  | tick => split <;> omega

theorem lag (h : History allow limit budget e c r t b) :
    e+384 ≤ 16*c + 43 + budget := by
  have := balance h
  omega

theorem barrier (h : History allow limit budget e c r t b)
    (closed : ∀ t, t = 1 ∨ t = 5 → ¬ allow limit t) : c ≤ limit := by
  induction h with
  | load | rewind | stall | idle | batch => omega
  | @tick e c r t b d prev rate gate ih =>
    have := balance prev
    split
    · by_cases eq : c = limit
      · subst c
        exact (closed (t+1) (by omega) (gate (by omega))).elim
      omega
    exact ih

/-- A load whose first column already equals the checkpoint
provides a tight example for every stall budget. -/
theorem saturate (start : e+384 = 16*c) :
    History allow c budget (e+43+budget) c (11+budget) 5 budget := by
  have load := History.load (allow := allow) (budget := budget) (Nat.le_refl c) start
  have idle := History.idle (d := 31) load (by decide)
  have batch := History.batch (d := 4) idle (by decide) (by decide)
  have a := History.tick (t := 6) (d := 4) batch (by decide) (by simp)
  have b := History.tick (t := 5) (d := 4) a (by decide) (by simp)
  have z : History allow c budget (e+43) c 11 5 0 := b
  simpa using History.stall (d := budget) z (by simp)

/-- Every camera value up to the bound has a witness in the
relaxation. Initial columns may be chosen independently of Mario. -/
theorem realise (start : 24 ≤ limit) (bound : edge+384 ≤ 16*limit+127) :
    ∃ c r t b, History allow limit 84 edge c r t b := by
  let x := min (edge/16) (limit-24)
  have eq : 16*x+384 = 16*(x+24) := by omega
  have load := History.load (allow := allow) (budget := 84) (show x+24 ≤ limit by omega) eq
  by_cases short : edge ≤ 16*x+115
  · let d := min 31 (edge-16*x)
    have idle := History.idle (d := d) load (by omega)
    have z := History.stall (d := edge-(16*x+d)) idle (by omega)
    rw [show 16*x+d+(edge-(16*x+d)) = edge by omega] at z
    exact ⟨_,_,_,_,z⟩
  · have idle := History.idle (d := 31) load (by decide)
    have batch := History.batch (d := 4) idle (by decide) (by decide)
    have a := History.tick (t := 6) (d := 4) batch (by decide) (by simp)
    have z : History allow limit 84 (16*x+43) (x+24) 11 5 0 :=
      History.tick (t := 5) (d := 4) a (by decide) (by simp)
    have h := History.stall (d := edge-(16*x+43)) z (by omega)
    rw [show 16*x+43+(edge-(16*x+43)) = edge by omega] at h
    exact ⟨_,_,_,_,h⟩

end Speedrun.Warps.CastleMeter
