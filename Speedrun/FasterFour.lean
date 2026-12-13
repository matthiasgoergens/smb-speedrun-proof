import Speedrun.AnyPercent
import Speedrun.TopSide

namespace Speedrun.Warps.Skid
open Selector

/-- A single candidate and a single sequence must pass all these
tests simultaneously. Neither collision coverage nor a vertical
model is assumed to obtain the witness. -/
structure Escape (rom : ROM) (x : Nat → Int) (a b : Nat)
    (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) (i : Nat) : Prop where
  impact : 466*256 ≤ x (a+1) ∧ x (a+1) < 469*256
  time : 1 ≤ i ∧ i ≤ 9
  fast : AirPair v f air i
  placement : ∀ j ≤ i+1, 474*256 ≤ x (b+j) ∧ x (b+j) < 488*256
  unclassified : ¬ PairContact rom x b v i
  neither : ∀ j, i ≤ j → j ≤ i+1 → ¬ FeetContact rom (x (b+j)) (v j)
  second : TopContact rom (x (b+2)) (v 2) ∨ FeetContact rom (x (b+2)) (v 2) →
    477*256 ≤ x b ∧ ¬ TerminalCoverage rom x a b
  reset : v 2 ≤ 255 → b = a+12 ∧ slip x a b ≤ 192 ∧ 477*256 ≤ x b

theorem escape (code : PairCode rom) (side : TopCode rom) (floor : BandCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (seq : Sequence rom x b v f air) : ∃ i, Escape rom x a b v f air i := by
  have r := seq.trace code.movement code.wall
  have trace : Recovery.Trace x b 24 v f :=
    ⟨r.start,fun j h ↦ r.step j (by omega),fun j h ↦ r.move j (by omega)⟩
  obtain ⟨i,lo,hi,fast,whereAt,miss⟩ :=
    escapePair code room short candidate opening left right trace
      (fun j h ↦ seq.calls j (by omega)) (seq.start code.wall).1
      (.inr (fun j _ h ↦ seq.calls j (by omega)))
  have before := secondBefore477 code.movement code.wall candidate left seq
  have slow := fun {p u} (hit : FeetContact rom p u) ↦
    hit.slow code.direction code.foot code.probe code.scroll code.head code.bump code.wall
  refine ⟨i,⟨left,right⟩,⟨lo,hi⟩,fast,whereAt,miss,?_,?_,?_⟩
  · intro j l h foot
    have := slow foot (whereAt j h).1 (whereAt j h).2
    obtain ⟨_,_,_,_,one,two⟩ := fast
    rcases (by omega : j = i ∨ j = i+1) with rfl | rfl <;> omega
  · intro contact
    have far : 477*256 ≤ x b := by
      apply Int.le_of_not_gt
      intro near
      obtain ⟨low,high,pos⟩ := before near
      rcases contact with top | foot
      · have := top.slow side code.wall low high
        omega
      have := slow foot low (by omega)
      omega
    exact ⟨far,fun cover ↦ Int.not_lt.mpr far (cover.bound floor candidate opening right)⟩
  · intro reset
    have sched := (schedule candidate opening).2.2 left right
    have endpt : b+26 ≤ n-6 :=
      roomForTail room opening (b := b+2) (by omega) (.inl (by omega))
    obtain ⟨clock,loss,_⟩ :=
      secondReset code.movement code.wall room short endpt candidate opening seq reset
    exact ⟨clock,loss,Int.le_of_not_gt (fun near ↦ by have := before near; omega)⟩

end Speedrun.Warps.Skid

namespace Speedrun.Warps.AnyPercent
open Skid

/-- On the direct itinerary charge the other splits as in direct_bound,
but leave the 4-2 drift unresolved. Every faster projection must
exhibit a specific exceptional pair in its only contact episode. -/
theorem fasterFour (code : PairCode rom) (side : TopCode rom) (floor : BandCode rom)
    (d : Direct axe) (covered : Covered d) (tunnel : Wall.Tunnel d.runOne)
    (castle : CastleRoute d.last) (path : FourTwo.Search d.runFour count x)
    (opening : Drop.Opening x s)
    (link : count = 1 → ∀ a b, 50 ≤ a → b+21+6+475 ≤ d.runFour →
      FourTwo.Contender x a b → ¬ FreezeSearch.Protected x b →
      466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧ ∃ v f air, Sequence rom x b v f air)
    (improve : axe < 17865) :
    count = 1 ∧ d.warpFour < 1891 ∧ ∃ a b v f air i, 50 ≤ a ∧ b+21+6+475 ≤ d.runFour ∧
      FourTwo.Contender x a b ∧ ¬ FreezeSearch.Protected x b ∧
      Sequence rom x b v f air ∧ Escape rom x a b v f air i := by
  have budget := remaining_budget covered
  have := Wall.split tunnel d.toFour
  obtain ⟨_,journey⟩ := castle
  have last : 2644 ≤ d.last := CastlePath.lower journey
  have fast : d.warpFour < 1891 := by omega
  obtain ⟨one,a,b,start,endpt,candidate,unprotected⟩ := FourTwo.contender path d.toEight fast
  obtain ⟨left,right,v,f,air,seq⟩ := link one a b start endpt candidate unprotected
  obtain ⟨n,_,_,_,_,room,roof,time⟩ := path
  have := Roof.lower roof
  obtain ⟨_,_,low,high⟩ := d.toEight
  obtain ⟨i,exceptional⟩ := Skid.escape code side floor room (by omega) candidate opening left right seq
  exact ⟨one,fast,a,b,v,f,air,i,start,endpt,candidate,unprotected,seq,exceptional⟩

end Speedrun.Warps.AnyPercent
#print axioms Speedrun.Warps.AnyPercent.fasterFour
