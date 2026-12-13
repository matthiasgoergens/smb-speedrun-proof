import Speedrun.Bonus

namespace Speedrun.Warps.Skid
open World11.Bonus

/-- In subpixels, the upper limit concerns speed plus the fraction
carried into the vertical adder. -/
def HeightSpeed (v : Int) (frac : Nat) := -1280 ≤ v ∧ v + (frac : Int) < 1536

theorem HeightSpeed.ordinary (lo : -1280 ≤ v) (hi : v ≤ 1280) (frac : Nat) (f : frac < 256) :
    HeightSpeed v frac := by unfold HeightSpeed; omega

private def safeFall (s : Flight) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | n+1 => (s.hold == 0 && s.v == 1024) ||
      (decide (-1280 ≤ s.v ∧ s.v + s.y%256 < 1536 ∧
        (s.v ≤ 1280 ∨ (s.v = 1288 ∧ (s.y%2048 = 240 ∨ s.y%2048 = 80)))) && safeFall s.step n)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem launches :
    (List.range 32).all (fun i ↦ safeFall (launch (i+1)) 60) = true := by
  decide +kernel

private theorem terminal (s : Flight) (hold : s.hold = 0) (speed : s.v = 1024) (n : Nat) :
    (s.after n).v = 1024 := by
  induction n generalizing s with
  | zero => exact speed
  | succ n ih =>
    apply ih s.step
    · simp [Flight.step,hold]
    simp [Flight.step,hold,speed]

private theorem run (s : Flight) (h : safeFall s fuel = true) (n : Nat) :
    -1280 ≤ (s.after n).v ∧ (s.after n).v + (s.after n).y%256 < 1536 ∧
    ((s.after n).v ≤ 1280 ∨ ((s.after n).v = 1288 ∧
      ((s.after n).y%2048 = 240 ∨ (s.after n).y%2048 = 80))) := by
  induction fuel generalizing s n with
  | zero => contradiction
  | succ k ih =>
    simp only [safeFall,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with ⟨hold,speed⟩ | ⟨now,more⟩
    · rw [terminal s hold speed n]
      omega
    cases n with
    | zero => exact now
    | succ n => exact ih s.step more n

theorem fastFlightCap (lo : 1 ≤ hold) (hi : hold ≤ 32) (n : Nat) :
    let s := (launch hold).after n
    HeightSpeed s.v (s.y%256).toNat := by
  have h := List.all_eq_true.mp launches (hold-1) (List.mem_range.mpr (by omega))
  rw [show hold-1+1 = hold by omega] at h
  have := run _ h n
  dsimp [HeightSpeed]
  omega

theorem fastPeak (lo : 1 ≤ hold) (hi : hold ≤ 32) (n : Nat) :
    let s := (launch hold).after n
    s.v ≤ 1280 ∨ (s.v = 1288 ∧ (s.y%2048 = 240 ∨ s.y%2048 = 80)) := by
  have h := List.all_eq_true.mp launches (hold-1) (List.mem_range.mpr (by omega))
  rw [show hold-1+1 = hold by omega] at h
  exact (run _ h n).2.2

/-- A six-pixel change is possible with a fractional launch. It cannot
skip offsets 0 through 4 unless the launch pixel was 7 modulo 8. -/
theorem fastNoSkip (lo : 1 ≤ hold) (hi : hold ≤ 32) (n : Nat)
    (pixel frac : Int) (aligned : pixel%8 ≠ 7) (lower : 0 ≤ frac) (upper : frac < 256) :
    let s := (launch hold).after n
    (256*pixel + frac + s.y)%4096 + s.v < 5376 := by
  have := fastPeak lo hi n
  dsimp only
  omega

/-- A misaligned launch can actually jump from offset 15 to offset 5. -/
theorem fastSkipExample :
    let a := (launch 3).after 20
    let y := 256*175 + 8 + a.y
    y%4096 = 4088 ∧ (y+a.v)%4096 = 1280 := by decide +kernel

/-- An instantaneous speed cap of 1280 would discard these phases. -/
theorem fastOvershoot :
    let a := (launch 3).after 20
    let b := (launch 21).after 33
    a.v = 1288 ∧ a.y%256 = 240 ∧ b.v = 1288 ∧ b.y%256 = 80 := by
  decide +kernel

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.fastNoSkip
#print axioms Speedrun.Warps.Skid.fastFlightCap
#print axioms Speedrun.Warps.Skid.fastOvershoot
