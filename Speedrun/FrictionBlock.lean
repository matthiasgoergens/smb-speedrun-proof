import Speedrun.PadBlock

namespace Speedrun.Selector

/-- The last CMP tests the speed left in A. The negative path computes
the magnitude by complementing A and adding one. -/
def saveMagnitude (m : RAM) (a : Byte) (post : RAM → Bool) :=
  choose (inv (a - 0).msb) (post (write m 0x700 a))
    (post (write m 0x700 (arithmetic (a ^^^ 255) 1 true false).1))

def updateBytes (m : RAM) (add : Bool) : Byte × Byte :=
  let low := arithmetic (m 0x705) (m 0x702) add (!add)
  let high := arithmetic (m 0x57) (m 0x701) add low.2
  (high.1,low.1)

def adjustTree (m : RAM) (add : Bool) (post : RAM → Bool) :=
  let (a,frac) := updateBytes m add
  let raw := write (write m 0x705 frac) 0x57 a
  let keep := saveMagnitude raw a post
  if add then
    let r := m 0x456
    choose (a-r).msb keep (post (write (write raw 0x57 r) 0x700 r))
  else
    let l := m 0x450
    choose (inv (a-l).msb) keep (saveMagnitude (write raw 0x57 l) l post)

/-- Exact branch tree of ImposeFriction. The fall-through after BPL
and BMI is unreachable, but is retained for instruction checking. -/
def FrictionBlock (rom : ROM) : Prop :=
  ∀ (s : CPU) (post : RAM → Bool),
    check rom post 40 0xb5cc s =
    let m := s.ram
    let speed := m 0x57
    let buttons := mask s.a (m 0x490)
    let plus := adjustTree m true post
    let minus := adjustTree m false post
    let shift := fun (b : Byte) => choose (inv (b.getLsbD 0)) minus plus
    choose (inv (equal buttons 0)) (shift buttons)
      (choose (equal speed 0) (post (write m 0x700 speed))
        (choose (inv speed.msb) minus (choose speed.msb plus (shift speed))))

end Speedrun.Selector
