import Speedrun.ImpactJump

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- Upper bound after impact, allowing a full 456 units on the
first update and doubled airborne friction thereafter. -/
def riseTravel : Nat → Int
  | 0 => 0
  | i+1 => riseTravel i + 16*((711+416*(i : Int))/256)

private theorem table {base : Int} {d n : Nat}
    (row : base = 4095 ∧ d = 10 ∨ base = 6399 ∧ d = 12)
    (lo : 2 ≤ n) (hi : n < d) :
    let r := d-n
    let gain := riseTravel r + 16
    let cost := deficit (ImpactRun.limit base) n + 256
    gain + 256*((6304-cost-640*(r : Int)+gain)/384) < 1841 := by
  have all : ∀ k : Fin 12, 2 ≤ k.val → k.val < d →
      let r := d-k.val
      let gain := riseTravel r + 16
      let cost := deficit (ImpactRun.limit base) k.val + 256
      gain + 256*((6304-cost-640*(r : Int)+gain)/384) < 1841 := by
    rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  exact all ⟨n,by omega⟩ lo hi

/-- A candidate must beat ordinary airborne acceleration by over
sixteen subpixels before the earliest possible descent. The tail
can use a full pixel every update, irrespective of collision type. -/
theorem ImpactRun.excess {speed : Byte} (code : MotionCode rom)
    (run : ImpactRun rom x j a speed) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (low : speed.toNat < 25) :
    let d := if speed.toNat < 16 then 10 else 12
    let t := min (b-(a+1)) (d-(a+1-j))
    riseTravel t + 16 < x (a+1+t) - x (a+1) := by
  obtain ⟨i,first,_,_,_,slow,medium⟩ := run.early code start opening candidate cap
  let d : Nat := if speed.toNat < 16 then 10 else 12
  let base : Int := if speed.toNat < 16 then 4095 else 6399
  let n := a+1-j
  let t := min (b-(a+1)) (d-n)
  have row : base = 4095 ∧ d = 10 ∨ base = 6399 ∧ d = 12 := by
    unfold base d
    split <;> omega
  have time := run.time
  have lo : 2 ≤ n := by unfold n; omega
  have hi : n < d := by unfold n d; split <;> omega
  have bound := table row lo hi
  have cost := run.price code (base := base) (by omega) (by omega)
    (by unfold base; split <;> omega)
  rw [show a-j+1=n by unfold n; omega] at cost
  obtain ⟨target,upper,_,room⟩ := candidate
  obtain ⟨_,_,length,_,_,_,lead,_,v,f,trace,_⟩ := target
  obtain ⟨move,recovery⟩ := pairedRecovery trace
  have pre := mono room run.start (by omega)
  have init := opening.cost
  have gain : 1841 ≤ x b - x (a+1) := by omega
  have budget : deficit (ImpactRun.limit base) n + 256 +
      640*((b : Int)-a-1) - (x b - x (a+1)) ≤ 6304 := by
    unfold lost at *
    omega
  have tail (u : Nat) (l : a+1+t ≤ u) (h : u ≤ b) :
      x u ≤ x (a+1+t) + 256*((u : Int)-a-1-t) := by
    induction l with
    | refl => omega
    | @step k l ih =>
      change a+1+t ≤ k at l
      have := ih (by omega)
      have := cap k (by omega) h
      rw [Nat.succ_eq_add_one]
      omega
  have last := tail b (by omega) (Nat.le_refl _)
  change riseTravel t + 16 < x (a+1+t) - x (a+1)
  by_cases full : t = d-n
  · dsimp only at bound
    rw [← full] at bound
    omega
  have small : riseTravel t ≤ 1648 :=
    (by decide +kernel : ∀ k : Fin 11, riseTravel k.val ≤ 1648) ⟨t,by omega⟩
  omega

def riseCount (speed : Byte) (j a b : Nat) :=
  min (b-(a+1)) ((if speed.toNat < 16 then 10 else 12)-(a+1-j))

/-- Link post-impact speed until the earliest possible descent.
Corrections may clear the speed byte or leave it alone. The raw
horizontal result need not coincide with the exit position. -/
def RiseCalls (rom : ROM) (x raw : Nat → Int) (a t : Nat) :=
  ∃ v : Nat → Int, v 0 ≤ 255 ∧
    ∀ i < t, ∃ w face next, v (i+1) ≤ max w 255 ∧
      Call rom (i+1) (x (a+1+i)) (raw i) (v i) w face next true

theorem RiseCalls.travel (code : MotionCode rom) (calls : RiseCalls rom x raw a t)
    (short : t ≤ 10) (plain : ∀ i < t, x (a+1+i+1) ≤ raw i) :
    x (a+1+t) - x (a+1) ≤ riseTravel t := by
  obtain ⟨v,init,moves⟩ := calls
  have step (i : Nat) (h : i ≤ t) :
      x (a+1+i) - x (a+1) ≤ riseTravel i ∧ v i ≤ 295+416*(i : Int) := by
    induction i with
    | zero => simp [riseTravel]; omega
    | succ i ih =>
      obtain ⟨dist,speed⟩ := ih (by omega)
      obtain ⟨w,_,_,reset,call⟩ := moves i h
      have := call.walkAir code (by omega)
      have := (call.bounds code).2.1
      have := plain i h
      rw [riseTravel,← Nat.add_assoc]
      omega
  exact (step t (by omega)).1

theorem ImpactRun.correction {speed : Byte} (code : MotionCode rom)
    (run : ImpactRun rom x j a speed) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (low : speed.toNat < 25) (calls : RiseCalls rom x raw a (riseCount speed j a b)) :
    ∃ i < riseCount speed j a b, raw i < x (a+1+i+1) := by
  apply Classical.byContradiction
  intro none
  have small : riseCount speed j a b ≤ 10 := by
    have := run.time
    unfold riseCount
    split <;> omega
  have ordinary := calls.travel code small (fun i h ↦ Int.le_of_not_gt fun gt ↦ none ⟨i,h,gt⟩)
  have extra := run.excess code start opening candidate cap low
  unfold riseCount at ordinary
  dsimp only at extra
  omega

/-- Unlike DescentGain, ordinary forward motion is permitted while
rising. No evidence is needed after the earliest descent. -/
def RiseCoverage (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  (∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256) ∧
  ∃ j speed raw, ImpactRun rom x j a speed ∧ speed.toNat < 25 ∧
    RiseCalls rom x raw a (riseCount speed j a b) ∧
    ∀ i < riseCount speed j a b, x (a+1+i+1) ≤ raw i

theorem RiseCoverage.excluded (code : MotionCode rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (cover : RiseCoverage rom x a b) : False := by
  obtain ⟨cap,_,_,_,run,low,calls,plain⟩ := cover
  obtain ⟨i,h,gain⟩ := run.correction code start opening candidate cap low calls
  exact Int.not_lt.mpr (plain i h) gain

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ImpactRun.excess
#print axioms Speedrun.Warps.Skid.ImpactRun.correction
#print axioms Speedrun.Warps.Skid.RiseCoverage.excluded
