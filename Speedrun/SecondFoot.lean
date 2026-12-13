import Speedrun.TerminalFlight
import Speedrun.EntryCrossing
import Speedrun.WallApproach

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- No drift contact assumptions. Only gains of eleven whole pixels
or more need the five late calls after the second recovery move. -/
def SecondFoot (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  ∃ v f, Recovery.Trace x b 21 v f ∧ FeetContact rom (x (b+2)) (v 2) ∧
    (11 ≤ x b/256 - x (a+1)/256 →
      ∃ air, Recovery.Trace x b 26 v f ∧
        TailCalls rom x (b+2) (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) air)

/-- A reset on the second recovery move, whatever its cause. -/
def SecondSlow (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ v f, Recovery.Trace x b 21 v f ∧ v 2 ≤ 255 ∧
    (11 ≤ x b/256 - x (a+1)/256 →
      ∃ air, Recovery.Trace x b 26 v f ∧
        TailCalls rom x (b+2) (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) air)

theorem SecondSlow.price (code : MotionCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (early : b ≤ 240) (slow : SecondSlow rom x a b) :
    b = a+12 ∧ slip x a b ≤ 192 ∧ 11 = x b/256 - x (a+1)/256 ∧
    8176 ≤ lost x a ∧ lost x a + slip x a b ≤ 8368 ∧
    640*(a : Int) - 7984 + slip x a b ≤ x (a+1) ∧
    (BrakeEvidence rom x n → lost x a + slip x a b ≤ 8352) := by
  obtain ⟨v,f,trace,reset,later⟩ := slow
  have gain : 11 ≤ x b/256 - x (a+1)/256 := by
    apply Int.le_of_not_gt
    intro slow
    have := secondSpeedOfGain candidate trace (by omega)
    omega
  obtain ⟨air,long,calls⟩ := later gain
  have shifted : Recovery.Trace x (b+2) 24 (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) := by
    refine ⟨reset,fun i hi ↦ long.step (2+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 2 i]
    exact long.move (2+i) (by omega)
  have endpt : b+2+24 ≤ n-6 := by
    have := room.start
    have := room.pipe
    have travel := mono room.cap (Nat.zero_le n) (Nat.le_refl n)
    unfold lost at travel
    omega
  obtain ⟨post,brake⟩ := budget24 code room short endpt
  have price := (tailPrice code shifted calls).1
  have init := trace.start
  have accel := (trace.step 0 (by decide)).gain
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := trace.move 0 (by decide)
  have second : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := trace.move 1 (by decide)
  simp only [Nat.reduceAdd] at accel
  have pre := candidate.2.2.1 s opening
  obtain ⟨impact,cap,_,_⟩ := candidate.1
  unfold slip lost at *
  exact ⟨by omega,by omega,by omega,pre,by omega,by omega,fun h ↦ by have := brake h; omega⟩

theorem SecondFoot.tight (code : PairCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (feet : SecondFoot rom x a b) :
    b = a+12 ∧ slip x a b ≤ 192 ∧ 11 = x b/256 - x (a+1)/256 ∧
    8176 ≤ lost x a ∧ lost x a + slip x a b ≤ 8368 ∧
    (a = 199 ∨ a = 200) ∧ 640*(a : Int) - 7984 + slip x a b ≤ x (a+1) ∧
    (BrakeEvidence rom x n → lost x a + slip x a b ≤ 8352) := by
  obtain ⟨left,right,v,f,trace,hit,later⟩ := feet
  obtain ⟨earliest,_,_,early,_,bound,_⟩ := (schedule candidate opening).2.2 left right
  have move := charge (recovery_window trace (k := 2) (by decide) (by decide))
  rw [show deficit Recovery.limit 2 = 1184 by decide] at move
  unfold lost at move
  have reset := hit.slow code.direction code.foot code.probe code.scroll code.head code.bump
    code.wall (secondProgress candidate trace left) (by omega)
  obtain ⟨time,cost,gain,pre,budget,limit,brake⟩ :=
    SecondSlow.price code.movement room short candidate opening (by omega)
      ⟨v,f,trace,reset,later⟩
  have nonneg : 0 ≤ slip x a b := by
    have := candidate.1.2.1
    unfold slip
    omega
  exact ⟨time,cost,gain,pre,budget,by omega,limit,brake⟩

#print axioms SecondSlow.price

def DriftCapAt (x : Nat → Int) (a b : Nat) :=
  ∀ t, a+1 ≤ t → t < b → x (t+1)-x t ≤ 256

theorem slipAt (cap : DriftCapAt x a b) (lo : a+1 ≤ t) (hi : t < b) :
    256 - slip x a b ≤ x (t+1) - x t := by
  have bound (i j : Nat) (l : a+1 ≤ i) (ord : i ≤ j) (h : j ≤ b) :
      x j - x i ≤ 256*((j : Int)-i) := by
    induction ord with
    | refl => omega
    | @step j prev ih =>
      change i ≤ j at prev
      have := ih (by omega)
      have := cap j (by omega) h
      rw [Nat.succ_eq_add_one]
      omega
  have := bound (a+1) t (by omega) lo (by omega)
  have := bound (t+1) b (by omega) hi (by omega)
  unfold slip
  omega

theorem SecondFoot.forced (code : PairCode rom) (empty : ClearFeet rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (feet : SecondFoot rom x a b) (cap : DriftCapAt x a b) (approach : Approach rom x a) :
    a = 200 ∧ b = 212 ∧ 120016 ≤ x 201 ∧ slip x a b ≤ 47 ∧
      ∀ t, a+1 ≤ t → t < b → 209 ≤ x (t+1) - x t := by
  obtain ⟨time,cost,_,_,_,cases,limit,_⟩ := feet.tight code room short candidate opening
  have right := feet.2.1
  have early := candidate.2.2.1 s opening
  have hit := candidate.1.1
  have nonneg : 0 ≤ slip x a b := by
    have := candidate.1.2.1
    unfold slip
    omega
  unfold lost at early
  have first := slipAt cap (t := a+1) (by omega) (by omega)
  have later : a = 200 := by
    rcases cases with h | h
    · have := approach.first code.movement code.wall empty (by omega)
        (cap (a+1) (by omega) (by omega))
      omega
    exact h
  subst a
  simp only [Nat.reduceAdd] at limit right
  exact ⟨rfl,by omega,by omega,by omega,fun t lo hi ↦ by have := slipAt cap lo hi; omega⟩

/-- Only require flight evidence on moves gaining at least 209
subpixels from the nine pixels preceding the solid left probe. -/
def RapidFlight (x : Nat → Int) (a b : Nat) :=
  ∃ c origin hold delay, origin ≤ 185 ∧ 1 ≤ hold ∧ hold ≤ 32 ∧
    ∀ k ≤ 8, let i := a+1+k
      i < b → 468*256 ≤ x i → x i < 477*256 → 209 ≤ x (i+1) - x i →
      let f := World11.Descent.flight c origin hold (delay+k)
      117*256 ≤ f.y ∧ 1280 ≤ f.y%4096 ∧ 0 ≤ f.v

theorem SecondFoot.noFlight (code : PairCode rom) (empty : ClearFeet rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (feet : SecondFoot rom x a b) (cap : DriftCapAt x a b) (approach : Approach rom x a)
    (flight : RapidFlight x a b) : False := by
  obtain ⟨rfl,rfl,start,_,gain⟩ := feet.forced code empty room short candidate opening cap approach
  have right : x 201 < 469*256 := feet.2.1
  have strip (k : Nat) (time : k ≤ 8) :
      468*256 ≤ x (201+k) ∧ x (201+k) < (469+(k : Int))*256 := by
    induction k with
    | zero => simp only [Nat.add_zero,Int.natCast_zero]; omega
    | succ k ih =>
      have := ih (by omega)
      have := cap (201+k) (by omega) (by omega)
      have := gain (201+k) (by omega) (by omega)
      rw [← Nat.add_assoc]
      omega
  obtain ⟨c,origin,hold,delay,height,lo,hi,seen⟩ := flight
  apply noNineProbes c origin hold delay height lo hi
  intro k time
  have := strip k time
  exact seen k time (by omega) this.1 (by change x (201+k) < _; omega)
    (gain (201+k) (by omega) (by omega))

#print axioms SecondFoot.noFlight

/-- Only the residual eleven-update schedule needs a further
classification. A single ordinary move after a reset suffices. -/
def FootExclusion (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  SecondFoot rom x a b ∧
    (b ≠ a+12 ∨ 192 < slip x a b ∨ 8368 < lost x a + slip x a b ∨
      x b/256 - x (a+1)/256 ≠ 11 ∨
      DriftEvidence rom x a b ∧
        ((∃ t i v w face next air, a+1 ≤ t ∧ t < b ∧ v ≤ 255 ∧
            Call rom i (x t) (x (t+1)) v w face next air) ∨
          ClearFeet rom ∧ Approach rom x a ∧ (a ≠ 200 ∨ 47 < slip x a b ∨ x 201 < 120016 ∨ RapidFlight x a b)))

theorem FootExclusion.excluded (code : PairCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (cover : FootExclusion rom x a b) : False := by
  obtain ⟨feet,bad⟩ := cover
  have := feet.tight code room short candidate opening
  rcases bad with h | h | h | h | ⟨cap,ordinary | ⟨empty,approach,miss⟩⟩
  · omega
  · omega
  · omega
  · omega
  · have cap := cap.limit code.movement code.wall candidate opening
    obtain ⟨t,_,_,_,_,_,_,lo,hi,slow,call⟩ := ordinary
    obtain ⟨step,travel,_⟩ := call.bounds code.movement
    have := step.gain
    have := slipAt cap lo hi
    omega
  have cap := cap.limit code.movement code.wall candidate opening
  have := feet.forced code empty room short candidate opening cap approach
  rcases miss with wrong | cost | low | flight
  · omega
  · omega
  · omega
  exact feet.noFlight code empty room short candidate opening cap approach flight

#print axioms SecondFoot.tight
#print axioms SecondFoot.forced
#print axioms FootExclusion.excluded
end Speedrun.Warps.Skid
