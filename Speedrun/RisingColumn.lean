import Speedrun.RisingSide

namespace Speedrun.Warps.Skid
open Selector Offsets

private theorem first {P : Nat → Prop} (h : P i) :
    ∃ k ≤ i, P k ∧ ∀ l < k, ¬ P l := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases earlier : ∃ k < i, P k
    · obtain ⟨k,lt,yes⟩ := earlier
      obtain ⟨l,_,p,prev⟩ := ih k lt yes
      exact ⟨l,by omega,p,prev⟩
    exact ⟨i,by omega,h,fun l lt p ↦ earlier ⟨l,lt,p⟩⟩

theorem ImpactRun.driftLoss {speed : Byte} (motion : MotionCode rom)
    (run : ImpactRun rom x j a speed) (low : speed.toNat < 25) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b) :
    slip x a b ≤ 975 := by
  have price := run.price motion (base := 6399) (by decide) (by decide) (by omega)
  have time := run.time
  have base (n : Nat) (long : 2 ≤ n) : 512 ≤ deficit (ImpactRun.limit 6399) n := by
    induction long with
    | refl => decide
    | step => rw [deficit]; omega
  have := base (a-j+1) (by omega)
  obtain ⟨target,upper,_,cap⟩ := candidate
  obtain ⟨_,_,length,_,_,_,lead,_,v,f,trace,_⟩ := target
  obtain ⟨move,recovery⟩ := pairedRecovery trace
  have pre := mono cap run.start (by omega)
  have init := opening.cost
  unfold slip
  unfold lost at *
  omega

/-- Even a retreat cannot reach pixel 461 from the first wall before
the first forward correction. The right endpoint allows the maximum
unassisted airborne travel on the preceding nine updates. -/
theorem RisePath.column (motion : MotionCode rom) (tree : JumpTree rom)
    (gate : FootGate rom) (wall : ImpedeBlock rom) (loop : Side.Code rom)
    (path : RisePath rom x raw j a b cpu side) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) :
    ∃ i < riseCount (cpu.ram 0x700) j a b, i < 10 ∧
      (∀ l < i, x (a+1+l+1) ≤ raw l) ∧
      462*256 + 49 + 256*(i : Int) ≤ raw i ∧ raw i < 474*256 ∧
      x (a+1+i+1) = raw i + 256 ∧
      leftPass rom (side i) (fun m ↦ m 0 == 1) = false := by
  obtain ⟨u,limit,push⟩ :=
    path.impact.correction motion start opening candidate path.cap path.low path.calls
  obtain ⟨i,prior,gain,prev⟩ := first (P := fun k ↦ raw k < x (a+1+k+1)) push
  have h := Nat.lt_of_le_of_lt prior limit
  obtain ⟨eq,fail⟩ := path.left tree gate wall loop h gain
  have time := path.impact.time
  have bounds : i < 10 ∧ a+1+i < b := by
    unfold riseCount at h
    split at h <;> omega
  have plain (l : Nat) (lt : l < i) := Int.le_of_not_gt (prev l lt)
  have calls : RiseCalls rom x raw a i := by
    obtain ⟨v,init,steps⟩ := path.calls
    exact ⟨v,init,fun k hk ↦ steps k (by omega)⟩
  have dist := calls.travel motion (by omega) plain
  have small : riseTravel i ≤ 1264 :=
    (by decide +kernel : ∀ k : Fin 10, riseTravel k.val ≤ 1264) ⟨i,bounds.1⟩
  have now := path.cap (a+1+i) (by omega) bounds.2
  have tail (k : Nat) (lo : a+1+i+1 ≤ k) (hi : k ≤ b) :
      x k ≤ x (a+1+i+1) + 256*((k : Int)-a-i-2) := by
    induction lo with
    | refl => omega
    | @step k lo ih =>
      change a+1+i+1 ≤ k at lo
      have := ih (by omega)
      have := path.cap k (by omega) hi
      rw [Nat.succ_eq_add_one]
      omega
  have last := tail b (by omega) (by omega)
  have loss := path.impact.driftLoss motion path.low start opening candidate
  unfold slip at loss
  exact ⟨i,h,bounds.1,plain,by omega,by omega,eq,fail⟩

/-- Same small-player setup as the coast proof. The seven cells
in column 29 are clear, with the coin cell needed only from Y=168. -/
def sideColumn (s : CPU) (pixel y : Nat) :=
  (sideSetup s y).store 0x86 (BitVec.ofNat 8 (pixel-256))

def ColumnCode (rom : ROM) :=
  ∀ s pixel y, 462 ≤ pixel → pixel < 474 → 72 ≤ y → y < 184 →
    leftPass rom (sideColumn s pixel y) (fun m ↦ m 0 == 1) = true

def ClearRise (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  ∃ raw j cpu side, RisePath rom x raw j a b cpu side ∧
    ∀ i < riseCount (cpu.ram 0x700) j a b, x (a+1+i+1) = raw i + 256 →
      462*256 ≤ raw i → raw i < 474*256 →
      ∃ s y, 72 ≤ y ∧ y < 184 ∧ side i = sideColumn s (raw i/256).toNat y

theorem ClearRise.excluded (motion : MotionCode rom) (tree : JumpTree rom)
    (gate : FootGate rom) (wall : ImpedeBlock rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (clear : ClearRise rom x a b) : False := by
  obtain ⟨left,right,raw,j,cpu,side,path,geometry⟩ := clear
  obtain ⟨i,h,_,_,lo,hi,eq,fail⟩ :=
    path.column motion tree gate wall loop start opening candidate left right
  obtain ⟨state,y,top,bottom,atSide⟩ := geometry i h eq (by omega) hi
  rw [atSide,column state _ y (by omega) (by omega) top bottom] at fail
  contradiction

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.RisePath.column
#print axioms Speedrun.Warps.Skid.ClearRise.excluded
