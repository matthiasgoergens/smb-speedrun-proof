import Speedrun.TerminalFall
import Speedrun.AirLanding

namespace Speedrun.Warps.Skid
open Selector NES

/-- The top row of the first 4-2 wall. -/
def topSetup (s : CPU) (p y : Nat) (used : Bool := false) : CPU :=
  let a := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (p-256))).store 0xeb 14
  (((a.store 0xce (BitVec.ofNat 8 y)).store 0x63d 0).store 0x64d 0).store 0x64e
    (if used then 0x23 else 0x52)

def topSide (rom : ROM) (s : CPU) (test : Byte → Bool) :=
  let ix : Byte := if s.ram 0x64e == 0x23 then 0 else 1
  let coin := go rom 0xdda4 ix 0xdda9 0xdfa1 (sub rom 0xdfa1 ix
    (go rom 0xddac ix 0xddae 0xdedd (sub rom 0xdedd ix
      (go rom 0xddb1 ix 0xddff 0xdf4b (fun u ↦ test (u.ram 0))))))
  let group := fun (x : Byte) next ↦ go rom 0xdf9a x 0xdf9a 0xdfb0 (fun t ↦
    execute rom (.rtsX ix) (sub rom 0xdf9d ix next) 10 0xdfb0 t x [])
  let tile := go rom 0xdd83 ix 0xdd9c 0xdebd (sub rom 0xdebd ix
    (go rom 0xdd9f ix 0xdda1 0xdf9a (group ix coin)))
  let right := go rom 0xdd95 0 0xdd73 0xe3ec (probe rom 0xe3ec
    (go rom 0xdd76 0 0xdd80 0xdf9a (group 0 tile)))
  go rom 0xdd5e 0 0xdd73 0xe3ec (probe rom 0xe3ec
    (go rom 0xdd76 0 0xdd92 0xe3ec (probe rom 0xe3ec right))) s

def TopCode (rom : ROM) :=
  ∀ s p y used test, 473 ≤ p → p < 478 → 120 ≤ y → y ≤ 132 →
    topSide rom (topSetup s p y used) test =
      choose (inv (equal (s.ram 0x1d) 0)) (test 1)
        (choose (inv (equal (BitVec.ofNat 8 ((s.ram 0x33).toNat + 255)) 0)) (test 1) (test 1))

/-- Project the selector byte at the side call. Link its pixel to
the probe and record both position and velocity on return. -/
def TopContact (rom : ROM) (x v : Int) :=
  ∃ (s u : CPU) (p y : Nat), 120 ≤ y ∧ y ≤ 132 ∧ coord u.ram / 256 = p ∧
    topSide rom (topSetup s p y) (fun d ↦ d == u.ram 0) = true ∧
    check rom (fun m ↦ decide (coord m = x ∧ (velocity m).units = v)) 36 0xdf4b u = true

theorem TopContact.slow (code : TopCode rom) (wall : ImpedeBlock rom)
    (hit : TopContact rom x v) (lo : 474*256 ≤ x) (hi : x < 478*256) : v ≤ 255 := by
  apply Int.le_of_not_gt
  intro fast
  obtain ⟨s,u,p,y,bottom,top,pixel,side,exit⟩ := hit
  obtain ⟨pos,speed⟩ := retained wall u (by omega : 256 ≤ v) exit
  have right : u.ram 0 = 1 := by
    rw [code s p y false _ (by omega) (by omega) bottom top] at side
    simp [choose] at side
    exact side.symm
  have result := right_wall wall u (fun p w _ ↦ decide (p = x ∧ w = v))
  rw [sameStore u _ _ right,exit,speed] at result
  simp only [ite_eq_right (by omega : ¬ v < 0),eq_comm (a := true),decide_eq_true_eq] at result
  omega

theorem secondProgress (candidate : FourTwo.Contender x a b)
    (trace : Recovery.Trace x b 21 v f) :
    466*256 ≤ x (a+1) → 474*256 ≤ x (b+2) := by
  have := remaining trace (j := 2) (by omega)
  have := candidate.1.2.2.2.2.2.2.1
  omega

/-- A reset on move two leaves at most 2,528 subpixels in the
next thirteen moves. Camera lead then requires eleven whole pixels
between the impact pixel and the release pixel. -/
theorem secondSpeedOfGain (candidate : FourTwo.Contender x a b)
    (trace : Recovery.Trace x b 21 v f)
    (gain : x b/256 - x (a+1)/256 ≤ 10) : 256 ≤ v 2 := by
  have := candidate.1.2.2.2.2.2.2.1
  apply Int.le_of_not_gt
  intro slow
  have shifted : Recovery.Trace x (b+2) 13 (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) := by
    refine ⟨(by omega : v 2 ≤ 255),fun i hi ↦ trace.step (2+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 2 i]
    exact trace.move (2+i) (by omega)
  have lead := Offsets.charge (Offsets.recovery_window shifted (k := 13) (by decide) (by decide))
  rw [show Offsets.deficit Recovery.limit 13 = 5792 by decide +kernel,
      show b+2+13=b+15 by omega] at lead
  have init := trace.start
  have accel := (trace.step 0 (by decide)).gain
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := trace.move 0 (by decide)
  have second : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := trace.move 1 (by decide)
  simp only [Nat.reduceAdd] at accel
  unfold Offsets.lost at lead
  omega

/-- From a release before pixel 477 the first two moves stay near
the wall. A speed reset would leave too little camera travel. -/
theorem secondByTrace (candidate : FourTwo.Contender x a b)
    (left : 466*256 ≤ x (a+1)) (trace : Recovery.Trace x b 21 v f)
    (release : x b < 477*256) :
    474*256 ≤ x (b+2) ∧ x (b+2) < 478*256 ∧ 256 ≤ v 2 := by
  have early := Offsets.charge (Offsets.recovery_window trace (k := 2) (by decide) (by decide))
  rw [show Offsets.deficit Recovery.limit 2 = 1184 by decide] at early
  unfold Offsets.lost at early
  have := secondProgress candidate trace left
  exact ⟨by omega,by omega,secondSpeedOfGain candidate trace (by omega)⟩

theorem secondBefore477 (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (candidate : FourTwo.Contender x a b)
    (left : 466*256 ≤ x (a+1))
    (seq : Sequence rom x b v f air) (release : x b < 477*256) :
    474*256 ≤ x (b+2) ∧ x (b+2) < 478*256 ∧ 256 ≤ v 2 := by
  have r := seq.trace motion wall
  have trace : Recovery.Trace x b 21 v f :=
    ⟨r.start,fun j h ↦ r.step j (by omega),fun j h ↦ r.move j (by omega)⟩
  exact secondByTrace candidate left trace release

theorem secondAtTop (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (candidate : FourTwo.Contender x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (seq : Sequence rom x b v f air) (gain : x b - x (a+1) ≤ 2048) :
    474*256 ≤ x (b+2) ∧ x (b+2) < 478*256 ∧ 256 ≤ v 2 := by
  exact secondBefore477 motion wall candidate left seq (by omega)

theorem noTopSide (motion : MotionCode rom) (wall : ImpedeBlock rom) (side : TopCode rom)
    (candidate : FourTwo.Contender x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (seq : Sequence rom x b v f air) (gain : x b - x (a+1) ≤ 2048) :
    ¬ TopContact rom (x (b+2)) (v 2) := by
  obtain ⟨lo,hi,fast⟩ := secondAtTop motion wall candidate left right seq gain
  intro hit
  have := hit.slow side wall lo hi
  omega

theorem noTopBand (motion : MotionCode rom) (wall : ImpedeBlock rom) (side : TopCode rom)
    (index : Index.Code rom bg hs pcs)
    (candidate : FourTwo.Contender x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (seq : Sequence rom x b v f air)
    (band : FallingBand x y w a b row g) (rate : 96 ≤ g)
    (calls : ∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1)))
    (phase : g ≤ 100 → ∀ i, a+1 ≤ i → i+8 < b → x i < x (i+1) →
      0 ≤ w i → w i ≤ 15 → MediumPhase (y i) (w i)) :
    ¬ TopContact rom (x (b+2)) (v 2) := by
  have time := candidate.1.2.2.1
  exact noTopSide motion wall side candidate left right seq
    (band.eight (fun i lo hi ↦ (calls i lo hi).cap motion index) (by omega) rate phase)

theorem noTopTerminal (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (side : TopCode rom) (floor : BandCode rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (seq : Sequence rom x b v f air) (cover : TerminalCoverage rom x a b) :
    ¬ TopContact rom (x (b+2)) (v 2) := by
  obtain ⟨lo,hi,fast⟩ := secondBefore477 motion wall candidate left seq
    (cover.bound floor candidate opening right)
  intro hit
  have := hit.slow side wall lo hi
  omega

/-- An alternative to classifying the first fast pair. Only the second
recovery contact is needed, with a single band or the final descent. -/
def SecondCoverage (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  (TerminalCoverage rom x a b ∨ ∃ y w row g, FallingBand x y w a b row g ∧ 96 ≤ g ∧
    ∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1)) ∧
      (g ≤ 100 → i+8 < b → x i < x (i+1) → 0 ≤ w i → w i ≤ 15 →
        ∃ origin holding, SafeOrigin row origin ∧ MediumFlight origin holding (y i) (w i))) ∧
  ∃ v f air, Sequence rom x b v f air ∧
    (TopContact rom (x (b+2)) (v 2) ∨ FeetContact rom (x (b+2)) (v 2))

theorem SecondCoverage.excluded (code : PairCode rom) (side : TopCode rom)
    (floor : BandCode rom) (index : Index.Code rom bg hs pcs)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (cover : SecondCoverage rom x a b) : False := by
  obtain ⟨left,right,drift,v,f,air,seq,contact⟩ := cover
  have release : x b < 477*256 := by
    rcases drift with terminal | ⟨y,w,row,g,band,rate,calls⟩
    · exact terminal.bound floor candidate opening right
    have duration := candidate.1.2.2.1
    have gain := band.eightOfMiss (fun i l h ↦ (calls i l h).1.cap code.movement index)
      (by omega) rate (fun limit i l h advance down near ↦ by
        obtain ⟨_,_,safe,flight⟩ := (calls i l (by omega)).2 limit h advance down near
        exact flight.miss safe down near)
    omega
  obtain ⟨lo,hi,fast⟩ := secondBefore477 code.movement code.wall candidate left seq release
  rcases contact with top | foot
  · have := top.slow side code.wall lo hi
    omega
  have := foot.slow code.direction code.foot code.probe code.scroll code.head
    code.bump code.wall lo (by omega)
  omega

theorem secondRooms (code : PairCode rom) (side : TopCode rom) (floor : BandCode rom)
    (index : Index.Code rom bg hs pcs) (path : FourTwo.Search ticks count x)
    (opening : Drop.Opening x s)
    (cover : count = 1 → ∀ a b, 50 ≤ a → b+21+6+475 ≤ ticks →
      FourTwo.Contender x a b → SecondCoverage rom x a b ∨
        PairCoverage rom x a b ∨ FreezeSearch.Protected x b) :
    FourTwo.Rooms ticks := by
  by_cases slow : 1052 ≤ ticks
  · exact FourTwo.attainable slow
  apply pairRooms code path opening
  intro one a b start endpt candidate
  rcases cover one a b start endpt candidate with
    second | other
  · exact (second.excluded code side floor index candidate opening).elim
  exact other

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.noTopSide
#print axioms Speedrun.Warps.Skid.noTopBand
#print axioms Speedrun.Warps.Skid.secondRooms
