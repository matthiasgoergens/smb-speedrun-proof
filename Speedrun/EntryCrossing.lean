import Speedrun.ShortPush

namespace Speedrun.Warps.Skid
open Selector

/-- The first pixel inside the wall. Motion and foot processing
must agree on both the exit position and the packed velocity. -/
def OrdinaryEntry (rom : ROM) (start finish : Int) :=
  ∃ i v w face next air, Call rom i start finish v w face next air ∧
    FeetContact rom finish w

theorem OrdinaryEntry.stopped {start finish : Int} (code : PairCode rom) (entry : FeetAt rom 469)
    (path : OrdinaryEntry rom start finish) (pixel : finish/256 = 469) : finish ≤ start := by
  obtain ⟨_,_,_,_,_,_,move,feet⟩ := path
  have := (move.bounds code.movement).2.1
  have := feet.slowAt code.direction (by rw [pixel]; exact entry) code.probe code.scroll
    code.head code.bump code.wall (by omega) (by omega)
  omega

/-- Only the two separated advancing probes need height bounds.
Intervening updates need no individual collision classification. -/
def DescentPair (i j : Nat) :=
  ∃ (y v : Nat → Int) (row g : Int), 96 ≤ g ∧ 0 ≤ v i ∧
    4096*row + 1280 ≤ y i ∧ y j < 4096*row + 4096 ∧
    (∀ t, i ≤ t → t < j →
      y t + v t ≤ y (t+1) ∧ min 1024 (v t + g) ≤ v (t+1)) ∧
    (g ≤ 100 → v i ≤ 15 → ∃ origin holding,
      SafeOrigin row origin ∧ MediumFlight origin holding (y i) (v i))

theorem DescentPair.close (path : DescentPair i j) : j < i+8 := by
  obtain ⟨y,v,row,g,rate,down,low,high,step,phase⟩ := path
  apply Nat.lt_of_not_ge
  intro far
  obtain ⟨limit,slow,distance⟩ :=
    (bandSpan i j (by omega) rate down (by omega) step).2.2.2 far
  obtain ⟨_,_,safe,flight⟩ := phase limit slow
  have := flight.miss safe down slow
  omega

/-- Only classify the last crossing if there is a later advance
at least eight updates away. -/
def EntryCrossing (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  FeetAt rom 469 ∧ 466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  DriftEvidence rom x a b ∧
  (∀ i j, a+1 ≤ i → i+8 ≤ j → j < b → x i < 469*256 →
    (∀ t, i < t → t ≤ b → 469*256 ≤ x t) → x j < x (j+1) →
    OrdinaryEntry rom (x i) (x (i+1)) ∨ DescentPair i j ∨
      ∃ y v g, TerminalFall rom x y v i b g) ∧
  ∃ v f, Recovery.Trace x b 21 v f ∧
    (TopContact rom (x (b+2)) (v 2) ∨ FeetContact rom (x (b+2)) (v 2))

theorem EntryCrossing.excluded (code : PairCode rom) (side : TopCode rom)
    (floor : BandCode rom) (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (cover : EntryCrossing rom x a b) : False := by
  obtain ⟨entry,left,right,cap,check,v,f,trace,contact⟩ := cover
  have cap := cap.limit code.movement code.wall candidate opening
  have near : x b < 477*256 := by
    apply Int.lt_of_not_ge
    intro far
    have length := candidate.1.2.2.1
    obtain ⟨i,lo,hi,before,after⟩ := lastBelow (b := b) (by omega) right
    have start : i-1+1 = i := by omega
    obtain ⟨p,j,l,gap,h,prior,_,gain⟩ :=
      separated (a := i-1) (b := b) (k := 8) (x := x)
        (fun t low high ↦ cap t (by omega) high) (by rw [start]; omega) (by omega)
    rw [start] at l prior
    have eq : p = i := by
      by_cases lt : i < p
      · have := after p lt (by omega)
        omega
      omega
    subst p
    rcases check i j lo gap h before after gain with ordinary | pair | ⟨_,_,_,fall⟩
    · have := cap i lo (by omega)
      have := after (i+1) (by omega) (by omega)
      have := ordinary.stopped code entry (by omega)
      omega
    · exact Nat.not_lt_of_ge gap pair.close
    have := (shortlist candidate opening).1
    have := fall.release floor (by omega) hi (by omega) before after
    omega
  obtain ⟨low,high,fast⟩ := secondByTrace candidate left trace near
  rcases contact with top | foot
  · have := top.slow side code.wall low high
    omega
  have := foot.slow code.direction code.foot code.probe code.scroll code.head code.bump
    code.wall low (by omega)
  omega

#print axioms OrdinaryEntry.stopped
#print axioms EntryCrossing.excluded

end Speedrun.Warps.Skid
