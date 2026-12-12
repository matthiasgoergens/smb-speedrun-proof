import Speedrun.PadBlock

namespace Speedrun.Selector

abbrev MoveTest := RAM → Byte → Bool

def loShift (v : Byte) := v <<< 1 <<< 1 <<< 1 <<< 1
def hiShift (v : Byte) := v >>> 1 >>> 1 >>> 1 >>> 1

/-- The fractional carry is rotated into zero before PHA. ROR puts
bit zero back in carry before adding the pixel. PLA recovers the
same bit when computing the displacement returned in A. -/
def moveTail (m : RAM) (delta extension : Byte) (post : MoveTest) :=
  let lo := loShift (m 0x57)
  let temp := write (write (write m 1 lo) 0 delta) 2 extension
  let frac := arithmetic (m 0x400) lo true false
  let saved := BitVec.ofNat 8 (0 + frac.2.toNat)
  let pixel := arithmetic (m 0x86) delta true (saved.getLsbD 0)
  let page := arithmetic (m 0x6d) extension true pixel.2
  let out := write (write (write temp 0x400 frac.1) 0x86 pixel.1) 0x6d page.1
  post out (arithmetic saved delta true false).1

def moveBody (m : RAM) (post : MoveTest) :=
  let high := hiShift (m 0x57)
  let extend := fun (d : Byte) =>
    choose (inv (d - 0).msb) (moveTail m d 0 post) (moveTail m d 255 post)
  choose (inv (ge high 8)) (extend high) (extend (high ||| 240))

def moveCheck (rom : ROM) (s : CPU) (x : Byte) (post : MoveTest) :=
  execute rom .rts (fun t => post t.ram t.a) 44 0xbf09 s x []

def MoveEntry (rom : ROM) : Prop :=
  ∀ (fuel : Nat) (s : CPU) (x : Byte) (post : MoveTest),
    execute rom .rts (fun t => post t.ram t.a) (fuel+3) 0xbf09 s x [] =
      choose (inv (equal (s.ram 0x70e) 0)) (post s.ram (s.ram 0x70e))
        (execute rom .rts (fun t => post t.ram t.a) (fuel+1) 0xbf0e (s.lda (s.ram 0x70e)) x [])

def MoveBody (rom : ROM) : Prop :=
  ∀ (m : RAM) (x y : Byte) (z c n : Bool) (post : MoveTest),
    execute rom .rts (fun t => post t.ram t.a) 42 0xbf0e ⟨m,0,y,z,c,n⟩ x [] =
      moveBody m post

end Speedrun.Selector
