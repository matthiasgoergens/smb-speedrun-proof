import Speedrun.ReleaseWindow

namespace Speedrun.Warps.WorldStore
open Skid

/-- Four or more successive positive speed bytes would lose at least 720
subpixels in a drift of at most twelve moves. The first three ordinary
moves gain at most 32, 64 and 96 subpixels respectively. -/
theorem slowAfterGain (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (loss : slip x a b ≤ 671) (time : b-(a+1) ≤ 12) (cap : DriftCapAt x a b)
    (lo : a+1 ≤ j) (hi : j < b) (gain : 97 ≤ x (j+1)-x j) : v (j+1) ≤ 255 := by
  apply Int.le_of_not_gt
  intro fast
  obtain ⟨p,left,right,low,above⟩ := lastBelow (z := 256) (by omega : a+1 ≤ j+1)
    (by omega : v (a+1) < 256)
  have before : p ≤ j := by
    by_cases eq : p = j+1
    · rw [eq] at low
      omega
    omega
  have run := steps.run left (by omega) (by omega : p+(j+1-p) ≤ b) (by omega)
    (fun t l h ↦ above t l (by omega))
  rw [show p+(j+1-p)=j+1 by omega] at run
  have pre := driftSegment cap (p := a+1) (q := p) (by omega) left (by omega)
  have post := driftSegment cap (p := j+1) (q := b) (by omega) hi (by omega)
  have short : j+1-p ≤ 3 := by
    apply Nat.le_of_not_gt
    intro long
    have table : ∀ k : Fin 13, 4 ≤ k.val →
        BurstSteps.distance k.val + 720 ≤ 256*(k.val:Int) := by decide
    have := table ⟨j+1-p,by omega⟩ long
    dsimp only at this
    unfold slip at loss
    omega
  have speed := (steps.speed left (by omega) (by omega : p+(j+1-p) ≤ b) (by omega)).1
  have move := (steps.move left (by omega) (by omega : p+(j-p) < b) (by omega)).2.1
  rw [show p+(j+1-p)=j+1 by omega] at speed
  rw [show p+(j-p)=j by omega] at move
  unfold BurstSteps.ceiling at speed
  omega

/-- At the last two release clocks an ordinary positive-speed move cannot
account for the second advance. It either follows a large advance, is
itself large, or hands its speed to the recovery at release. -/
def FinalGate (x : Nat → Int) (a b i j : Nat) :=
  GateSpan x a b i j ∧ j ≤ i+9 ∧ x (j+1)<479*256 ∧
    slip x a b ≤ 671 ∧ b-(a+1) ≤ 12 ∧ DriftCapAt x a b ∧
    ((33 ≤ x (j+1)-x j ∧ 97 ≤ x j-x (j-1)) ∨ 97 ≤ x (j+1)-x j ∨ j+1=b)

theorem EndLink.finalSlow (gate : FinalGate x a b i j) (link : EndLink x a b j v) :
    v ≤ 255 := by
  obtain ⟨⟨lo,gap,hi,_⟩,_,_,loss,time,cap,condition⟩ := gate
  unfold EndLink at link
  split at link
  · obtain ⟨r,g,rfl,trace⟩ := link
    exact trace.start
  obtain ⟨vel,f,rfl,slow,steps⟩ := link
  rcases condition with ⟨gain,prev⟩ | large | last
  · have prior := slowAfterGain steps slow loss time cap (j := j-1)
      (by omega) (by omega) (by rw [show j-1+1=j by omega]; exact prev)
    rw [show j-1+1=j by omega] at prior
    obtain ⟨w,step,out,move,_⟩ := steps j (by omega) hi
    have := step.gain
    omega
  · exact slowAfterGain steps slow loss time cap (by omega) hi large
  contradiction

theorem RestartEnd.finalExcluded (code : DriftCode rom) (gate : FinalGate x a b i j)
    (path : RestartEnd rom x a b j (j-i-1)) : False :=
  path.excludedOfSlow code gate.1 gate.2.1 gate.2.2.1 (fun _ ↦ EndLink.finalSlow gate)

#print axioms slowAfterGain
#print axioms RestartEnd.finalExcluded
end Speedrun.Warps.WorldStore
