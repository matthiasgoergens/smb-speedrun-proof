import Speedrun.WallCells
import Speedrun.BandLanding

namespace Speedrun.Warps.Skid.PadMotion.Sites
open Selector Draw

def onFloor (s : CPU) (p y : Nat) :=
  ((atProbe s p y).store 0x70e 0).store 0x68d 0x54

/-- With both feet over column 29, follow the floor path through
the down-pipe check. No coin, direction or button values are fixed. -/
def FloorStopCode (rom : ROM) :=
  ∀ s p y test, 461 ≤ p → p < 468 → 176 ≤ y → y ≤ 180 →
    bandStop rom 0x54 (onFloor s p y) test =
      choose (s.ram 0x9f).msb false
        (choose (equal (mask (s.ram 0x0b) 4) 0) (test 0 0) (test 0 0))

end Speedrun.Warps.Skid.PadMotion.Sites
