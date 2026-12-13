import Speedrun.FinalTrace

namespace Speedrun.Warps.RecoveryBoundary
open Offsets FreezeSearch Skid Skid.PipeScroll WorldStore

/-- Splice a tight abstract recovery into a room. The first three
drift moves give up 671+d-p units. Rounding recovery displacement
down to a multiple of 16 preserves each speed bound and both tight
endpoints. No controller claim is made. -/
private def pos (y : Nat → Int) (p d : Int) (i : Nat) : Int :=
  if i ≤ 50 then (Drop.play i).x
  else if i ≤ 200 then 640*(i:Int)-8176
  else if i ≤ 203 then 120063-p + 32*((i:Int)-201)
  else if i < 213 then 120160-d + 256*((i:Int)-204)
  else if i ≤ 234 then 122464-d + 16*((y (i-213)-y 0)/16)
  else 640*(i:Int)-20992-d-deficit stop (i-570)

/-- The ordinary room, camera, motion and recovery constraints permit
both sides of the 624-unit guard. One unit below it, detailed recovery
evidence would contradict the release position. -/
theorem boundary (code : DriftCode rom) (feet : ClearFeet rom)
    (pads : PadMotion.Code rom) (p d : Int)
    (phase : 0 ≤ p ∧ p ≤ 15) (shift : 0 ≤ d ∧ d ≤ 16) :
    ∃ x, Room x 576 1 ∧ Drop.Opening x Drop.play ∧ MotionPrefix x 200 213 ∧
      FourTwo.Contender x 200 213 ∧ PipeBudget x 200 213 576 ∧
      x 576 = 1348*256+624-d ∧ slip x 200 213 = 671+d-p ∧
      (p = 15 → d%16 = 0 → ∀ i, x i%16 = 0) ∧
      (¬ ∃ u g, Recovery.Trace x 213 21 u g ∧ PadMotion.Samples rom x 213 u g 16) ∧
      (ReleaseCheck rom x 200 213 576 ↔ d = 0) ∧
      (d = 0 → FirstWallRange x 200 213 ∧ (∃ i j, LastPair x 200 213 i j) ∧
        ¬ LastCheck rom x 200 213) := by
  obtain ⟨y,v,f,r,lead,price⟩ := pairedRecovery_tight
  unfold lost at price
  let x := pos y p d
  have opening : Drop.Opening x Drop.play :=
    { Drop.witness with pos := fun i hi ↦ by simp [x,pos,hi] }
  have atRecovery (i : Nat) (lo : 213 ≤ i) (hi : i ≤ 234) :
      x i = 122464-d+16*((y (i-213)-y 0)/16) := by
    simp [x,pos,hi,show ¬ i ≤ 50 by omega,show ¬ i ≤ 200 by omega,
      show ¬ i ≤ 203 by omega,show ¬ i < 213 by omega]
  have trace : Recovery.Trace x 213 21 v f := by
    refine ⟨r.start,r.step,?_⟩
    intro i hi
    have := r.move i hi
    rw [atRecovery _ (by omega) (by omega),atRecovery _ (by omega) (by omega)]
    simp only [Nat.zero_add,Nat.add_assoc,Nat.add_sub_cancel_left] at *
    omega
  have drift (i : Nat) (l : 201 ≤ i) (h : i < 213) : x (i+1)-x i ≤ 256 := by
    by_cases last : i = 212
    · subst i
      change 122464-d+16*((y 0-y 0)/16)-(120160-d+256*8) ≤ 256
      omega
    unfold x pos
    repeat' first | omega | split
  have cap : ∀ i < 576, x (i+1) ≤ x i + 640 := by
    intro i hi
    by_cases early : i < 50
    · have := opening.window i early
      rw [Nat.zero_add] at this
      omega
    by_cases start : i = 50
    · subst i
      have eq : x 50 = 23824 := by change (Drop.play 50).x = 23824; decide +kernel
      rw [eq]
      change 640*51-8176 ≤ (23824 : Int)+640
      decide
    by_cases walk : i ≤ 200
    · unfold x pos
      repeat' first | omega | split
    by_cases skid : i < 213
    · have := drift i (by omega) skid
      omega
    by_cases recov : i < 234
    · have h := recovery_window trace (k := 21) (by decide) (by decide) (i-213) (by omega)
      rw [show 213+(i-213) = i by omega] at h
      omega
    by_cases last : i = 234
    · subst i
      change 640*235-20992-d-0 ≤ 122464-d+16*((y 21-y 0)/16)+640
      omega
    have sub : deficit stop (i-570) ≤ deficit stop (i+1-570) := by
      by_cases low : i < 570
      · rw [show i-570=0 by omega,show i+1-570=0 by omega]
        exact Int.le_refl _
      rw [show i+1-570=i-570+1 by omega,deficit]
      omega
    unfold x pos
    repeat' first | omega | split
  have impact : x (200+1) = 120063-p := by change 120063-p+32*(201-201) = _; omega
  have before : x 200 = 119824 := rfl
  have release : x 213 = 122464-d := by rw [atRecovery _ (by decide) (by decide)]; simp
  have camera : x (213+15) = 125744-d := by
    rw [atRecovery _ (by decide) (by decide)]
    change 122464-d+16*((y 15-y 0)/16) = _
    omega
  have endpt : x (213+21) = 128768-d := by
    rw [atRecovery _ (by decide) (by decide)]
    change 122464-d+16*((y 21-y 0)/16) = _
    omega
  have pipe : x 576 = 1348*256+624-d := by
    change 640*576-20992-d-1936 = _
    omega
  have room : Room x 576 1 := by
    refine ⟨by change (Drop.play 0).x ≤ 40*256; decide,opening.window,cap,by decide,
      ⟨134,?_,by omega⟩,?_,by omega⟩
    · exact .run (.bump (.run .start (b := 200) (w := 112) (by decide) (by decide))
        (b := 213) (w := 134) (by omega) (by unfold Average; omega) (by decide)
        (by omega) trace) (by decide) (by decide)
    intro i h
    have eq (j : Nat) (lo : 570 ≤ j) :
        x j = 640*(j:Int)-20992-d-deficit stop (j-570) := by
      unfold x pos
      repeat' first | omega | split
    rw [eq _ (by omega),eq _ (by omega),show 576-6+i+1-570=i+1 by omega,
      show 576-6+i-570=i by omega,deficit]
    omega
  have motion : MotionPrefix x 200 213 := by
    refine ⟨fun _ ↦ 0,fun _ ↦ 1,by decide,?_⟩
    intro i l h
    change BurstStep (x i) (x (i+1)) 0 0 1 1
    exact ⟨0,⟨by decide,by omega,by omega⟩,by decide,by omega,
      fun _ _ ↦ drift i l (by omega),by omega⟩
  have candidate : FourTwo.Contender x 200 213 := by
    have first : ¬ v 1 ≤ 255 := by
      intro slow
      have := delayed trace slow
      omega
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,v,f,trace,fun h ↦ (first h).elim⟩,
      ?_,fun _ _ ↦ ?_,fun i h ↦ cap i (by omega)⟩
    all_goals try unfold lost
    all_goals omega
  have budget := pipeBudget room (by decide) (by decide) candidate opening (by omega)
  have releaseCheck : ReleaseCheck rom x 200 213 576 ↔ d = 0 := by
    change LateRecovery rom x 200 213 576 ↔ d = 0
    constructor
    · intro check
      have := check.price code.pair.movement room (by decide) candidate budget (by decide)
      unfold lost at this
      omega
    intro eq _ near
    omega
  have grid (align : p = 15) (offset : d%16 = 0) (i : Nat) : x i%16 = 0 := by
    have brake (j : Nat) : deficit stop j%16 = 0 := by
      induction j with
      | zero => decide
      | succ j ih => rw [deficit]; omega
    have := brake (i-570)
    unfold x pos
    split
    · rename_i h
      have all : ∀ j : Fin 51, (Drop.play j.val).x%16 = 0 := by decide +kernel
      exact all ⟨i,by omega⟩
    repeat' first | omega | split
  refine ⟨x,room,opening,motion,candidate,budget,pipe,by unfold slip; omega,grid,?_,releaseCheck,?_⟩
  · rintro ⟨u,g,recovery,calls⟩
    have := calls.price pads code.pair.movement recovery
    unfold lost at this
    omega
  intro exactLimit
  have window := firstWallRange code feet room opening candidate motion budget
    (by decide) (by omega) (by omega) (by omega) (releaseCheck.mpr exactLimit)
  exact ⟨window,window.pair,fun h ↦ h.excluded code window room.start opening candidate⟩

#print axioms boundary
end Speedrun.Warps.RecoveryBoundary
