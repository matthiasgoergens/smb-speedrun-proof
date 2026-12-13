import Speedrun.AirLanding

namespace Speedrun.Warps.Skid
open Selector NES

/-- The top row of the first 4-2 wall. -/
def topSetup (s : CPU) (p y : Nat) : CPU :=
  let a := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (p-256))).store 0xeb 14
  (((a.store 0xce (BitVec.ofNat 8 y)).store 0x63d 0).store 0x64d 0).store 0x64e 0x52

def topSide (rom : ROM) (s : CPU) (test : Byte → Bool) :=
  let coin := go rom 0xdda4 1 0xdda9 0xdfa1 (sub rom 0xdfa1 1
    (go rom 0xddac 1 0xddae 0xdedd (sub rom 0xdedd 1
      (go rom 0xddb1 1 0xddff 0xdf4b (fun u ↦ test (u.ram 0))))))
  let group := fun (x : Byte) next ↦ go rom 0xdf9a x 0xdf9a 0xdfb0 (fun t ↦
    execute rom (.rtsX 1) (sub rom 0xdf9d 1 next) 10 0xdfb0 t x [])
  let tile := go rom 0xdd83 1 0xdd9c 0xdebd (sub rom 0xdebd 1
    (go rom 0xdd9f 1 0xdda1 0xdf9a (group 1 coin)))
  let right := go rom 0xdd95 0 0xdd73 0xe3ec (probe rom 0xe3ec
    (go rom 0xdd76 0 0xdd80 0xdf9a (group 0 tile)))
  go rom 0xdd5e 0 0xdd73 0xe3ec (probe rom 0xe3ec
    (go rom 0xdd76 0 0xdd92 0xe3ec (probe rom 0xe3ec right))) s

def TopCode (rom : ROM) :=
  ∀ s p y test, 474 ≤ p → p < 478 → 120 ≤ y → y ≤ 132 →
    topSide rom (topSetup s p y) test =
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
    rw [code s p y _ (by omega) (by omega) bottom top] at side
    simp [choose] at side
    exact side.symm
  have result := right_wall wall u (fun p w _ ↦ decide (p = x ∧ w = v))
  rw [sameStore u _ _ right,exit,speed] at result
  simp only [ite_eq_right (by omega : ¬ v < 0),eq_comm (a := true),decide_eq_true_eq] at result
  omega

/-- Eight pixels of drift are too few to reach the far side of
the wall on recovery move two. A speed reset is already too late. -/
theorem secondAtTop (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (seq : Sequence rom x b v f air) (gain : x b - x (a+1) ≤ 2048) :
    474*256 ≤ x (b+2) ∧ x (b+2) < 478*256 ∧ 256 ≤ v 2 := by
  have sched := (schedule candidate opening).2.2 left right
  have endpt : b+26 ≤ n-6 :=
    roomForTail room opening (b := b+2) (by omega) (.inl (by omega))
  have r := seq.trace motion wall
  have trace : Recovery.Trace x b 21 v f :=
    ⟨r.start,fun j h ↦ r.step j (by omega),fun j h ↦ r.move j (by omega)⟩
  have early := Offsets.charge (Offsets.recovery_window trace (k := 2) (by decide) (by decide))
  rw [show Offsets.deficit Recovery.limit 2 = 1184 by decide] at early
  unfold Offsets.lost at early
  have := remaining trace (j := 2) (by omega)
  have := candidate.1.2.2.2.2.2.2.1
  refine ⟨by omega,by omega,?_⟩
  apply Int.le_of_not_gt
  intro slow
  obtain ⟨clock,loss,_⟩ :=
    secondReset motion wall room short endpt candidate opening seq (by omega)
  unfold slip at loss
  omega

theorem noTopSide (motion : MotionCode rom) (wall : ImpedeBlock rom) (side : TopCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (seq : Sequence rom x b v f air) (gain : x b - x (a+1) ≤ 2048) :
    ¬ TopContact rom (x (b+2)) (v 2) := by
  obtain ⟨lo,hi,fast⟩ := secondAtTop motion wall room short candidate opening left right seq gain
  intro hit
  have := hit.slow side wall lo hi
  omega

theorem noTopBand (motion : MotionCode rom) (wall : ImpedeBlock rom) (side : TopCode rom)
    (index : Index.Code rom bg hs pcs)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (seq : Sequence rom x b v f air)
    (band : FallingBand x y w a b row g) (rate : 96 ≤ g)
    (calls : ∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1)))
    (phase : g ≤ 100 → ∀ i, a+1 ≤ i → i+8 < b → x i < x (i+1) →
      0 ≤ w i → w i ≤ 15 → MediumPhase (y i) (w i)) :
    ¬ TopContact rom (x (b+2)) (v 2) := by
  have time := candidate.1.2.2.1
  exact noTopSide motion wall side room short candidate opening left right seq
    (band.eight (fun i lo hi ↦ (calls i lo hi).cap motion index) (by omega) rate phase)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.noTopSide
#print axioms Speedrun.Warps.Skid.noTopBand
