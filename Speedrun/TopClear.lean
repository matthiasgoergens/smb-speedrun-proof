import Speedrun.TopSide

namespace Speedrun.Warps.Skid
open Selector NES

/-- Start at the first foot probe. The open space above column 30
has three empty rows across columns 29 and 30. -/
def clearSetup (s : CPU) (p y : Nat) :=
  let a := topSetup s p y
  let b := ((a.store 0x61d 0).store 0x62d 0).store 0x61e 0
  (b.store 0x62e 0).store 0x63e 0

/-- A direct return through both iterations of the side loop.
Carry the selector, index and all writes across the probes. -/
def clearSides (rom : ROM) (test : Int → Bool) (s : CPU) :=
  let right := go rom 0xdd95 0 0xdd73 0xe3ec (probe rom 0xe3ec
    (go rom 0xdd76 0 0xdd92 0xe3ec (probe rom 0xe3ec
      (fun u ↦ execute rom .rts (fun v ↦ test (coord v.ram)) 6 0xdd95 u 0 []))))
  go rom 0xdd5e 0 0xdd73 0xe3ec (probe rom 0xe3ec
    (go rom 0xdd76 0 0xdd92 0xe3ec (probe rom 0xe3ec right))) s

/-- Check the empty-foot path and the two upward paths through
the tile classifier. In each case require a side-loop return. -/
def clearPath (rom : ROM) (s : CPU) (test : Int → Bool) :=
  let rise := fun t ↦ execute rom (.before 0xdd5e) (clearSides rom test) 4 0xdd20 t 1 []
  let group := go rom 0xdf9a 0 0xdf9a 0xdfb0 (fun t ↦
    execute rom (.rtsX 1) (sub rom 0xdf9d 1 rise) 10 0xdfb0 t 0 [])
  leftFoot rom s fun l ↦ rightFoot rom l fun r ↦
    if l.a = 0 then
      if r.a = 0 then execute rom (.before 0xdd5e) (clearSides rom test) 7 0xdd0a r 0 [l.a]
      else execute rom (.call 0xdd15 0xdfa1)
        (sub rom 0xdfa1 0 (go rom 0xdd18 0 0xdd1d 0xdf9a group)) 10 0xdd0a r 0 [l.a]
    else execute rom (.call 0xdd1d 0xdf9a) group 10 0xdd0a r 0 [l.a]

def ClearCode (rom : ROM) :=
  ∀ s p y test, 476 ≤ p → p ≤ 482 → 75 ≤ y → y < 120 →
    clearPath rom (clearSetup s p y) test =
      let same := test (coord (clearSetup s p y).ram)
      if y < 112 then same else choose (s.ram 0x9f).msb same false

/-- A final forward correction, on the ordinary small-player map.
Project the actual foot entry onto the map bytes used by clearPath.
If the evaluator reaches a return its final X must agree with the
observed exit. A different path needs only the wall transfer trace. -/
def LastProbe (rom : ROM) (exitX y v : Int) :=
  ∃ (s u : CPU) (p : Nat),
    let t := clearSetup s p (y/256).toNat
    coord t.ram / 256 = p ∧
    (112*256 ≤ y → y < 120*256 → v < 0 → (s.ram 0x9f).msb = true) ∧
    Background.ProbeTrace rom t.ram u.ram 0xdcf6 ∧
    -40 ≤ signedByte (velocity u.ram).speed ∧ (velocity u.ram).units ≤ 255 ∧
    check rom (fun m ↦ decide (coord m = exitX)) 36 0xdf4b (u.store 0 2) = true ∧
    clearPath rom t (fun z ↦ decide (z ≠ exitX)) = false

/-- The wall handler requires a one-pixel change. A direct return
has unchanged position, excluding even a fractional crossing. -/
theorem LastProbe.height (clear : ClearCode rom) (wall : ImpedeBlock rom)
    (code : Background.ProbeCode rom) (last : LastProbe rom exitX y v)
    (lo : 477*256 ≤ exitX) (hi : exitX < 484*256)
    (bottom : 75*256 ≤ y) (rising : 112*256 ≤ y → v < 0) : 120*256 ≤ y := by
  apply Int.le_of_not_gt
  intro high
  obtain ⟨s,u,p,pixel,sign,trace,range,slow,hit,seen⟩ := last
  have same := (trace.keep code (.inr rfl)).1
  rw [left_push wall u range slow (fun z _ _ ↦ decide (z = exitX)),decide_eq_true_eq] at hit
  have limit : coord u.ram < 16777216 := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin]
    omega
  rw [clear s p _ _ (by omega) (by omega) (by omega) (by omega)] at seen
  have diff : decide (coord (clearSetup s p (y/256).toNat).ram ≠ exitX) = true :=
    decide_eq_true (by omega)
  rw [diff] at seen
  split at seen
  · exact Bool.noConfusion seen
  · rw [sign (by omega) high (rising (by omega))] at seen
    simp [choose] at seen

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.LastProbe.height
