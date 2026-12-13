import Speedrun.WallSchedule
import Speedrun.SkidFlight

namespace Speedrun.Warps.Skid
open Selector Offsets NES

private theorem lateCalls {k : Nat} (bound : k ≤ 3) (seq : Sequence rom x b v f air) :
    TailCalls rom x (b+k) (fun i ↦ v (k+i)) (fun i ↦ f (k+i)) (fun i ↦ air (k+i)) := by
  intro i lo hi
  rw [Nat.add_assoc b k i]
  obtain ⟨s,reg,g,pad,buttons,ready,speed,face,_,rest⟩ := seq.calls (k+i) (by omega)
  exact ⟨s,reg,g,pad,buttons,ready,speed,face,by omega,rest⟩

/-- Calls are indexed from zero. These are recovery moves four to seven. -/
def AfterReset (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) :=
  ∀ j, 3 ≤ j → j ≤ 6 → air j = true ∧ f (j+1) ≠ 1 ∧ 416*(j : Int)-496 ≤ v (j+1)

/-- A second reset leaves thirteen moves before the camera test.
Ten drift ticks would miss even with the best impact fraction.
Twelve would use too much time on the way to the pipe. -/
theorem secondReset (code : MotionCode rom) (wall : ImpedeBlock rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) (reset : v 2 ≤ 255) :
    b = a+12 ∧ slip x a b ≤ 192 ∧ slip x a b - 160 ≤ x (b+2) - x b ∧
      (x (b+2) - x b ≤ slip x a b - 144 → 248 ≤ v 2) ∧
      (BrakeEvidence rom x n → slip x a b ≤ 176 ∧ slip x a b - 144 ≤ x (b+2) - x b) ∧
      512 ≤ v 3 ∧ f 3 ≠ 1 ∧ AfterReset v f air := by
  have r := seq.trace code wall
  have shifted : Recovery.Trace x (b+2) 24 (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) := by
    refine ⟨reset,fun i hi ↦ r.step (2+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 2 i]
    exact r.move (2+i) (by omega)
  have first : x (b+1) - x b ≤ 32 := by
    have := r.start
    have := (r.step 0 (by decide)).gain
    have := r.move 0 (by decide)
    simp only [Nat.reduceAdd,Nat.add_zero] at *
    omega
  have second : x (b+2) - x (b+1) ≤ 0 := by
    have h : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := r.move 1 (by decide)
    omega
  have lead := charge (recovery_window shifted (k := 13) (by decide) (by decide))
  rw [show deficit Recovery.limit 13 = 5792 by decide +kernel,
      show b+2+13=b+15 by omega] at lead
  have calls := lateCalls (by decide : 2 ≤ 3) seq
  obtain ⟨post,better⟩ := budget24 (b := b+2) code room short (by omega)
  have price := (tailPrice code shifted calls).1
  have pre := candidate.2.2.1 s opening
  obtain ⟨hit,pushes,duration,_,_,_,rise,_⟩ := candidate.1
  have tight : lost x (b+2) + 7712 ≥ lost x (b+2+24) := by
    unfold lost at *
    omega
  have small : Recovery.Trace x (b+2) 21 (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) :=
    ⟨shifted.start,fun i hi ↦ shifted.step i (by omega),fun i hi ↦ shifted.move i (by omega)⟩
  have tail := (tailLoss code shifted calls).1
  have sixth : 2643 < v 8 ∨ (2415 < v 8 ∧ f 8 ≠ 1) := by
    apply Classical.byContradiction
    intro bad
    have slow : v 8 ≤ 2415 ∨ (v 8 ≤ 2643 ∧ f 8 = 1) := by omega
    have low := (sixthPrice small ((seq.calls 8 (by decide)).details code).1 slow).1
    unfold lost at tight tail
    omega
  have flight : AfterReset v f air := by
    have core := flightCore (k := 2) (air := fun i ↦ air (2+i)) code small
      (fun i _ hi ↦ by rw [Nat.add_assoc b 2 i]; exact seq.calls (2+i) (by omega)) sixth
    intro j lo hi
    obtain ⟨fly,face,speed,_⟩ := core (j-2) (by omega)
    rw [show 2+(j-2) = j by omega] at fly
    rw [show 2+(j-2+1) = j+1 by omega] at face speed
    exact ⟨fly (by omega),face,by omega⟩
  have fast : 512 ≤ v 3 ∧ f 3 ≠ 1 := by
    by_cases fail : 512 ≤ v 3 ∧ f 3 ≠ 1
    · exact fail
    have slow : 512 ≤ v 3 → f 3 = 1 := by omega
    have turn := ((seq.calls 3 (by decide)).details code).1
    have maxSpeed : v 3 ≤ 711 := by
      have h : v 3 ≤ max (v 2) 0 + 456 := (r.step 2 (by decide)).gain
      omega
    have flip : 512 ≤ v 3 → f 3 = 1 → f 4 ≠ 1 → v 4 ≤ 255 :=
      fun h ↦ turn (by omega) (by omega)
    have low := (slowRelease small flip slow).1
    unfold lost at tight tail
    omega
  have force : x (b+2) - x b ≤ slip x a b - 144 → 248 ≤ v 2 := by
    intro back
    apply (fastForce code shifted calls ?_).2.1
    unfold slip at back
    unfold lost at *
    omega
  refine ⟨?_,?_,?_,force,?_,fast.1,fast.2,flight⟩
  all_goals unfold lost at *
  · omega
  · unfold slip
    omega
  · unfold slip
    omega
  intro brake
  have := better brake
  unfold slip
  omega

/-- The room starts near the origin and its duration is bounded,
so a wrapped subtraction cannot explain a wall observation. -/
private theorem correction (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (time : j ≤ n) (t : CPU) (seen : (coord t.ram - 256) % 16777216 = x j) :
    x j = coord t.ram - 256 := by
  have range : 0 ≤ coord t.ram ∧ coord t.ram < 16777216 := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin]
    omega
  have cap := mono room.cap (Nat.zero_le j) time
  have := room.start
  unfold lost at cap
  omega

/-- Observe move two immediately before and after the right-wall
routine. The first call here is the pre-correction observation of
move two. Its speed bound follows from the motion code. -/
def SecondWall (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int)
    (f : Nat → Nat) (air : Nat → Bool) :=
  ∃ t : CPU,
    Call rom 1 (x (b+1)) (coord t.ram) (v 1) (velocity t.ram).units (f 1) (f 2) (air 1) ∧
    check rom (fun m ↦ decide (coord m = x (b+2) ∧ (velocity m).units = v 2))
      36 0xdf4b (t.store 0 1) = true

theorem noSecondWall (code : MotionCode rom) (wall : ImpedeBlock rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) :
    ¬ SecondWall rom x b v f air := by
  rintro ⟨t,call,seen⟩
  rw [right_wall wall t (fun p u _ ↦ decide (p = x (b+2) ∧ u = v 2))] at seen
  have r := seq.trace code wall
  have forward : 0 ≤ (velocity t.ram).units := by
    apply Int.le_of_not_gt
    intro back
    simp only [back,↓reduceIte,decide_eq_true_eq] at seen
    have reset : v 2 ≤ 255 := by omega
    obtain ⟨_,_,_,_,_,fast,_⟩ := secondReset code wall room short endpt candidate opening seq reset
    have gain : v 3 ≤ max (v 2) 0 + 456 := (r.step 2 (by decide)).gain
    omega
  simp only [ite_eq_right (Int.not_lt.mpr forward),decide_eq_true_eq] at seen
  have reset : v 2 ≤ 255 := by omega
  obtain ⟨_,_,enough,force,_⟩ := secondReset code wall room short endpt candidate opening seq reset
  have pushes := candidate.1.2.1
  unfold slip at enough force
  have start := r.start
  have gain : v 1 ≤ max (v 0) 0 + 456 := (r.step 0 (by decide)).gain
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := r.move 0 (by decide)
  have second := (call.bounds code).1.gain
  have travel := (call.bounds code).2.1
  have := correction room short (j := b+2) (by omega) t seen.1
  omega

/-- Drift loss plus any backward correction on the first recovery move. -/
def firstLoss (x : Nat → Int) (a b : Nat) : Int :=
  slip x a b + x b - x (b+1)

/-- The camera and the pipe impose opposite bounds on drift duration.
A one-pixel correction after at most 32 subpixels of travel leaves
only the middle three rows. -/
theorem firstReset (code : MotionCode rom) (wall : ImpedeBlock rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) (reset : v 1 ≤ 255) :
    ((b = a+10 ∧ firstLoss x a b ≤ 79) ∨
     (b = a+11 ∧ firstLoss x a b ≤ 335) ∨
     (b = a+12 ∧ firstLoss x a b ≤ 591) ∨
     (b = a+13 ∧ firstLoss x a b ≤ 416) ∨
     (b = a+14 ∧ firstLoss x a b ≤ 32)) ∧
    (x (b+1) - x b ≤ -224 →
      10 ≤ b-a-1 ∧ b-a-1 ≤ 12 ∧ slip x a b ≤ 367 ∧ 256 ≤ v 2) := by
  have r := seq.trace code wall
  have shifted : Recovery.Trace x (b+1) 24 (fun i ↦ v (1+i)) (fun i ↦ f (1+i)) := by
    refine ⟨reset,fun i hi ↦ r.step (1+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 1 i]
    exact r.move (1+i) (by omega)
  have small : Recovery.Trace x (b+1) 21 (fun i ↦ v (1+i)) (fun i ↦ f (1+i)) :=
    ⟨shifted.start,fun i hi ↦ shifted.step i (by omega),fun i hi ↦ shifted.move i (by omega)⟩
  have eight := firstEight small (j := 8) (by decide)
  have win : Window x (b+1+8) 6 (fun i ↦ Recovery.limit (8+i)) := by
    intro i hi
    rw [Nat.add_assoc (b+1) 8 i]
    exact recovery_window small (k := 21) (by decide) (by decide) (8+i) (by omega)
  have lead := charge win
  rw [show deficit (fun i ↦ Recovery.limit (8+i)) 6 = 1968 by decide +kernel,
      show b+1+8+6=b+15 by omega] at lead
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := r.move 0 (by decide)
  have post := (budget24 (b := b+1) code room short (by omega)).1
  have price := (tailPrice code shifted (lateCalls (by decide : 1 ≤ 3) seq)).1
  have pre := candidate.2.2.1 s opening
  have again (slow : v 2 ≤ 255) :=
    (secondReset code wall room short endpt candidate opening seq slow).2.2.1
  obtain ⟨hit,pushes,duration,_,_,_,rise,_⟩ := candidate.1
  unfold firstLoss slip
  unfold lost at *
  constructor
  · omega
  intro back
  have second : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := r.move 1 (by decide)
  unfold slip at again
  omega

/-- Non-negative incoming speed selects the correcting branch.
A negative incoming speed passes through without a push. -/
def FirstWall (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int)
    (f : Nat → Nat) (air : Nat → Bool) :=
  ∃ t : CPU, 0 ≤ (velocity t.ram).units ∧
    Call rom 0 (x b) (coord t.ram) (v 0) (velocity t.ram).units (f 0) (f 1) (air 0) ∧
    check rom (fun m ↦ decide (coord m = x (b+1) ∧ (velocity m).units = v 1))
      36 0xdf4b (t.store 0 1) = true

theorem firstWall (code : MotionCode rom) (wall : ImpedeBlock rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) (hit : FirstWall rom x b v f air) :
    256 ≤ v 2 ∧ ((b = a+11 ∧ slip x a b ≤ 111) ∨
      (b = a+12 ∧ slip x a b ≤ 367) ∨ (b = a+13 ∧ slip x a b ≤ 192)) := by
  obtain ⟨t,forward,call,seen⟩ := hit
  rw [right_wall wall t (fun p u _ ↦ decide (p = x (b+1) ∧ u = v 1))] at seen
  simp only [ite_eq_right (Int.not_lt.mpr forward),decide_eq_true_eq] at seen
  have := correction room short (j := b+1) (by omega) t seen.1
  have start := seq.start wall
  have gain := (call.bounds code).1.gain
  have travel := (call.bounds code).2.1
  have back : x (b+1) - x b ≤ -224 := by omega
  obtain ⟨rows,bounds⟩ := firstReset code wall room short endpt candidate opening seq (by omega)
  have h := bounds back
  unfold firstLoss at rows
  exact ⟨h.2.2.2,by omega⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.secondReset
#print axioms Speedrun.Warps.Skid.noSecondWall
#print axioms Speedrun.Warps.Skid.firstReset
#print axioms Speedrun.Warps.Skid.firstWall
