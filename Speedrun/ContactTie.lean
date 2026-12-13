import Speedrun.ContactClock

namespace Speedrun.Warps.WorldStore
open AnyPercent OpenFourExample

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

/-- The synthetic eight-push trajectory satisfies the local displacement
bounds, including the 16-move prefix test. No controller is asserted. -/
theorem syntheticRoom :
    FreezeSearch.RoomWith pos (FreezeSearch.MotionPrefix pos) 574 1 := by
  have segment : FreezeSearch.MotionPrefix pos 199 208 := by
    refine ⟨fun _ ↦ 100,fun _ ↦ 3,by decide,?_⟩
    intro i lo hi
    have bound : ∀ j : Fin 8, pos (200+j.val+1) - pos (200+j.val) ≤ 256 := by decide +kernel
    have move := bound ⟨i-200,by omega⟩
    simp only [show 200+(i-200) = i by omega] at move
    change Skid.BurstStep (pos i) (pos (i+1)) 100 100 3 3
    refine ⟨100,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> omega
  refine ⟨room.start,opening.window,cap,room.room,⟨132,?_,by decide +kernel⟩,room.brake,room.pipe⟩
  exact .run (.bump (.run .start (b := 199) (w := 112) (by decide) (by decide))
    (b := 208) (w := 132) (by decide +kernel) segment (by decide)
    (by decide +kernel) (v := OpenFourExample.speed) (f := face)
    ⟨trace.start,fun i h ↦ trace.step i (by omega),fun i h ↦ trace.move i (by omega)⟩)
    (by decide) (by decide)

/-- Paying a whole extra frame rule in the castle makes FastClocks
false at equality. The earlier model can use the unclassified trace. -/
theorem shiftedTie (rom : Selector.ROM) :
    ∃ d : Direct 17865, Covered d ∧ Wall.Tunnel d.runOne ∧ CastleRoute d.last ∧
      MotionSearch d.runFour 1 pos ∧ Drop.Opening pos Drop.play ∧ Classified rom d pos 1 ∧
      d.warpFour = 1870 ∧ d.last = 2665 ∧ ¬ ExactSplits d := by
  refine ⟨ending 2665,covered_reference,.inl Wall.reference,?_,
    ⟨574,475,_,_,_,syntheticRoom,Roof.witness,by decide⟩,opening,?_,rfl,rfl,?_⟩
  · obtain ⟨_,_,_,_,_,l,c,t,w,z,time⟩ := castle_ref
    exact ⟨_,CastlePath.direct l c t w z (Nat.le_trans time (by decide))⟩
  · intro clock
    have late : 2665 ≤ 2664 := clock.last
    omega
  · intro split
    exact (by decide : 1870 ≠ 1891) split.2.2.2.1

theorem syntheticUncovered (code : ContactCode rom) : ¬ RoomCoverage rom pos 574 1 := by
  intro cover
  have := cover.lower code syntheticRoom opening
  omega

#print axioms shiftedTie
#print axioms syntheticUncovered
end Speedrun.Warps.WorldStore
