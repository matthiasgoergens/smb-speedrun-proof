import Speedrun.SelectorModel

namespace Speedrun.Selector

def write (m : RAM) (addr : Nat) (v : Byte) : RAM :=
  fun i => if i = addr then v else m i

/-- Branch tree at SaveJoyp, with the state read before movement. -/
def saveTree (m : RAM) (post : RAM → Bool) : Bool :=
  let ab := mask (m 0x6fc) 192
  let lr := mask (m 0x6fc) 3
  let ud := mask (m 0x6fc) 12
  let saved := write (write (write m 10 ab) 12 lr) 11 ud
  let cleared := write (write saved 12 0) 11 0
  choose (equal (mask ud 4) 0) (post saved)
    (choose (inv (equal (m 0x1d) 0)) (post saved)
      (choose (equal lr 0) (post saved) (post cleared)))

def PadBlock (rom : ROM) : Prop :=
  ∀ (s : CPU) (post : RAM → Bool),
    run rom (some (0xb12b,0xb329)) post 32 0xb0e9 s =
    let m := s.ram
    let enabled := saveTree m post
    let disabled := saveTree (write m 0x6fc 0) post
    choose (equal (m 14) 11) (post m)
      (choose (inv (equal (m 0x74e) 0)) enabled
        (choose (inv (equal (BitVec.ofNat 8 ((m 0xb5).toNat + 255)) 0)) disabled
          (choose (inv (ge (m 0xce) 208)) enabled disabled)))

def DirectionBlock (rom : ROM) : Prop :=
  ∀ (s : CPU) (post : RAM → Bool),
    run rom (some (0xb14c,0xaf93)) post 7 0xb141 s =
    let m := s.ram
    choose (equal (m 0x57) 0) (post m)
      (choose (inv (m 0x57).msb) (post (write m 0x45 1)) (post (write m 0x45 2)))

end Speedrun.Selector
