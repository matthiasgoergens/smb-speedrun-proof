import Speedrun.WallClock

namespace Speedrun.Warps.Skid.PadMotion.Sites
open Selector

/-- The first left side probe can pick up the coin instead of
advancing to the second iteration. Follow the tile classifiers,
including their X register, to the branch into coin processing. -/
def sidePickup (rom : ROM) (s : CPU) :=
  let group := fun (x : Byte) (post : CPU → Bool) ↦
    go rom 0xdf9a x 0xdf9a 0xdfb0 (fun t ↦
      execute rom (.rtsX 3) (sub rom 0xdf9d 3 post) 10 0xdfb0 t x [])
  let coin := go rom 0xdda4 3 0xdda9 0xdfa1 (sub rom 0xdfa1 3 (fun t ↦
    execute rom (.before 0xde05) (fun _ ↦ true) 2 0xddac t 3 []))
  let classify := go rom 0xdd9f 3 0xdda1 0xdf9a (group 3 coin)
  let tile := go rom 0xdd83 3 0xdd9c 0xdebd (sub rom 0xdebd 3 classify)
  go rom 0xdd5e 0 0xdd73 0xe3ec (probe rom 0xe3ec
    (go rom 0xdd76 0 0xdd80 0xdf9a (group 0 tile))) s

def withCoin (s : CPU) (p y : Nat) :=
  let t := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (p-256))).store 0xeb 14
  (t.store 0xce (BitVec.ofNat 8 y)).store 0x67d 0xc2

structure Tiles (rom : ROM) : Prop where
  layout : Draw.Layout rom
  foot : ∀ s p y, 462 ≤ p → p < 468 → 165 ≤ y → y ≤ 175 →
    secondFoot rom (withCoin s p y) = false
  side : ∀ s p y, 462 ≤ p → p < 468 → 168 ≤ y → y < 184 →
    sidePickup rom (withCoin s p y) = true

end Speedrun.Warps.Skid.PadMotion.Sites
