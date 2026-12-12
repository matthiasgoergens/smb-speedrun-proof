import Speedrun.Selector

namespace Speedrun.Selector

@[irreducible] def both (p q : Bool) := p && q

def Animation (rom : ROM) : Prop :=
  ∀ (ram : RAM) (a y : Byte) (z c n : Bool)
    (run dir speed force : Byte)
    (_h : run = if 28 ≤ ram 0x700 then ram 0x700 else
      if (ram 0x6fc &&& 127) != 0 && (ram 0x6fc &&& 3) == ram 0x45 then 0 else ram 0x703)
    (_d : dir = if (ram 0x6fc &&& 127) != 0 && (ram 0x6fc &&& 3) != ram 0x45 &&
      ram 0x700 < 11 then ram 0x33 else ram 0x45)
    (_v : speed = if (ram 0x6fc &&& 127) != 0 && (ram 0x6fc &&& 3) != ram 0x45 &&
      ram 0x700 < 11 then 0 else ram 0x57)
    (_f : force = if (ram 0x6fc &&& 127) != 0 && (ram 0x6fc &&& 3) != ram 0x45 &&
      ram 0x700 < 11 then 0 else ram 0x705),
    check rom (fun m => both (equal (m 0x703) run) (both (equal (m 0x45) dir)
      (both (equal (m 0x57) speed) (equal (m 0x705) force))))
      30 0xb58f ⟨ram,a,y,z,c,n⟩ = true

def Selector (rom : ROM) : Prop :=
  ∀ (ram : RAM) (a y : Byte) (z c n : Bool)
    (_land : ram 0x74e ≠ 0)
    (run fast turn : Bool) (timer lo hi left right : Byte)
    (_hr : run = if ram 0x1d != 0 then decide (25 ≤ ram 0x700) else
      ram 0xc == ram 0x45 && ((ram 0xa &&& 64) != 0 || ram 0x783 != 0))
    (_hf : fast = (ram 0x703 != 0 || 33 ≤ ram 0x700))
    (_ht : turn = (ram 0x33 != ram 0x45))
    (_h : timer = if ram 0x1d == 0 && ram 0xc == ram 0x45 &&
      (ram 0xa &&& 64) != 0 then 10 else ram 0x783)
    (_l : left = if run then 216 else 232)
    (_r : right = if ram 0xe = 7 then 12 else if run then 40 else 24)
    (_v : lo = if turn then (if run then 200 else if fast then 160 else 48)
      else if run then 228 else if fast then 208 else 152)
    (_w : hi = if turn then 1 else 0),
    check rom (fun m => both (equal (m 0x783) timer) (both (equal (m 0x450) left)
      (both (equal (m 0x456) right) (both (equal (m 0x702) lo) (equal (m 0x701) hi)))))
      48 0xb51c ⟨ram,a,y,z,c,n⟩ = true

end Speedrun.Selector
