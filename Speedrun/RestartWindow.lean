import Speedrun.SearchRetries

namespace Speedrun.Warps.Retry
open Selector Offsets

/-- A restarted player covers the remaining distance from page zero.
Only the ordinary 2.5-pixel cap is imposed at this stage. -/
def RestartRun (n : Nat) (x : Nat → Int) :=
  11 ≤ n ∧ 3368*256 ≤ x n - x 0 ∧ ∀ i < n, x (i+1) - x i ≤ 640

theorem mustAdvance (run : RestartRun n x) (fast : n ≤ 1355) :
    2048 ≤ x 11 - x 0 := by
  obtain ⟨start,goal,cap⟩ := run
  have tail := mono (fun i h ↦ show x (i+1) ≤ x i + 640 from by
    have := cap i h
    omega) start (Nat.le_refl n)
  unfold lost at tail
  omega

theorem restartSlow (run : RestartRun n x) (start : Window x 0 11 recover) :
    1356 ≤ n := by
  apply Nat.le_of_not_gt
  intro fast
  have need := mustAdvance run (by omega)
  have price := charge start
  rw [show deficit recover 11 = 5072 by decide] at price
  unfold lost at price
  simp only [Nat.zero_add] at price
  omega

/-- The last attempt has only the distance price in Attempts.
Extract the actual movement and waiting budgets for the one loss. -/
theorem shortHammer (safe : Code rom) (schedule : Schedule rom [.hammer] c 1)
    (short : c ≤ 2121) :
    ∃ t n wait, Travel 640 (3408-40) n ∧ Delay wait ∧
      flag 301 0 0 0 153 (t+n) + wait ≤ c ∧ 1348 ≤ n ∧ t+n ≤ 1355 ∧
      229 ≤ wait ∧ wait ≤ 236 ∧ ∀ x, RestartRun n x → 2048 ≤ x 11 - x 0 := by
  generalize count : 1 = k at schedule
  cases schedule with
  | ordinary _ tail => cases tail; contradiction
  | retry part tail =>
    cases tail
    simp only [Nat.add_zero] at count short
    subst_vars
    obtain ⟨w,l,g,cost,steps,wait,path,run,pos,time⟩ := part
    cases path
    cases run with
    | loss s camera page code move delay rest =>
      cases rest with
      | done finish =>
        rename_i t wait n
        obtain ⟨_,rfl,low,hi,loW,hiW⟩ :=
          hammerWindow safe code move delay finish (Nat.le_trans time short)
        exact ⟨t,n,wait,finish,delay,time,low,hi,loW,hiW,
          fun _ h ↦ mustAdvance h (by omega)⟩

/-- Grant the maximum doubled running acceleration on all eleven
updates, even if the actual input or facing would give less. -/
theorem restartWindow (trace : Recovery.Trace x 0 11 v f) :
    Window x 0 11 recover := by
  have speed (i : Nat) (time : i ≤ 11) : v i ≤ 255 + 456*(i : Int) := by
    induction i with
    | zero => simpa using trace.start
    | succ i ih =>
      have := ih (by omega)
      have := (trace.step i time).gain
      omega
  intro i hi
  have := speed (i+1) hi
  have := trace.move i hi
  unfold recover
  omega

/-- Evidence only on the final 8-3 attempt, if that level lost a
life. Grant free failed movement, a free door walk and no extra
restart work. The flag timer may count both attempts. -/
def RestartFinish (c : Nat) :=
  ∃ t n wait x v f, Delay wait ∧ RestartRun n x ∧ Recovery.Trace x 0 11 v f ∧
    flag 301 0 0 0 153 (t+n) + wait ≤ c

/-- From a stationary horizontal frame, allow arbitrary inputs
and choices of air and ground movement on each of the first eleven
updates. All subsequent motion uses only the displacement cap. -/
theorem RestartFinish.ofFrames (state : Nat → World11.Accel.Frame)
    (initial : (state 0).Ready) (rest : (state 0).velocity.units = 0)
    (delay : Delay wait) (run : RestartRun n x)
    (pos : ∀ i ≤ 11, (state i).x = x i)
    (steps : ∀ i < 11, ∃ pad, (state i).next pad = state (i+1))
    (time : flag 301 0 0 0 153 (t+n) + wait ≤ c) : RestartFinish c := by
  have ready (i : Nat) (hi : i ≤ 11) : (state i).Ready := by
    induction i with
    | zero => exact initial
    | succ i ih =>
      obtain ⟨pad,eq⟩ := steps i hi
      rw [← eq]
      exact (state i).ready_next pad (ih (by omega))
  refine ⟨t,n,wait,x,fun i ↦ (state i).velocity.units,fun i ↦ (state i).face,
    delay,run,⟨by omega,?_,?_⟩,time⟩
  · intro i hi
    obtain ⟨pad,eq⟩ := steps i hi
    rw [← eq]
    exact Recovery.ofFrame _ pad (ready i (by omega))
  · intro i hi
    obtain ⟨pad,eq⟩ := steps i hi
    simp only [Nat.zero_add,← pos (i+1) hi,← pos i (by omega),← eq]
    have dx : ((state i).next pad).x =
        (state i).x + 16*(((state i).next pad).velocity.units / 256) := rfl
    omega

theorem finishPrice (run : RestartFinish c) : 2122 ≤ c := by
  obtain ⟨_,_,_,_,_,_,delay,run,start,time⟩ := run
  have := delay_bound delay
  have := restartSlow run (restartWindow start)
  simp [flag,World11.Route.drops] at time
  omega

/-- Only the one-loss 8-3 branch needs acceleration evidence.
All other losses already exceed the improvement budget. -/
theorem noSavingWithLoss (safe : Code rom)
    (h : AroundWith (fun c ↦ hammer = 1 → RestartFinish c) rom frames other hammer)
    (loss : 0 < other+hammer) : 17865 ≤ frames := by
  obtain ⟨c,_,low,price,start⟩ := aroundCost safe h
  by_cases one : hammer = 1
  · have := finishPrice (start one)
    omega
  omega

end Speedrun.Warps.Retry
#print axioms Speedrun.Warps.Retry.noSavingWithLoss

namespace Speedrun.Warps.WorldStore
open Selector

/-- In the open search, every schedule fitting a competitive
8-3 loss lacks even this short initial acceleration history. -/
theorem lossObstruction (ok : Sound step) (safe : Retry.Code rom)
    (run : RetrySearch rom step ws es axe losses)
    (fast : axe < 17865) (loss : 0 < losses) :
    losses = 1 ∧ 17857 ≤ axe ∧ ∃ c, Retry.Schedule rom [.hammer] c 1 ∧
      2114 ≤ c ∧ c ≤ 2121 ∧ ¬ Retry.RestartFinish c := by
  obtain ⟨one,low,c,schedule,start,finish⟩ := earlyLoss ok safe run fast loss
  exact ⟨one,low,c,schedule,start,finish,fun h ↦ by have := Retry.finishPrice h; omega⟩

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.lossObstruction
#print axioms Speedrun.Warps.Retry.finishPrice
#print axioms Speedrun.Warps.Retry.restartSlow
#print axioms Speedrun.Warps.Retry.shortHammer
#print axioms Speedrun.Warps.Retry.RestartFinish.ofFrames
