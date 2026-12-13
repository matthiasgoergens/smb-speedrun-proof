import Speedrun.SkidCPU

namespace Speedrun.Warps.Skid
open Selector

/-- A small-player jump from the floor in the first 4-2 wall.
At the head probe, assume the block above has already been used
and the coin to the left of the solid floor is gone. Keep horizontal speed and
force, and all other unspecified memory, arbitrary. -/
def embedded (s : CPU) (pixel : Nat) : CPU :=
  let a := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (pixel-256))).store 0xeb 14
  let b := ((a.store 0xce 172).store 0x9f 252).store 0x45 1
  let c := ((b.store 0x66e 0x23).store 0x67e 0x52).store 0x67f 0x52
  {((c.store 0x67d 0).store 0x70e 0) with y := 14}

/-- Trace the head and both feet. Match each JSR destination, RTS,
and the tail jump to the horizontal correction. Retain the saved
left tile across the second foot call. -/
def probe (rom : ROM) (pc : Nat) (post : CPU → Bool) (t : CPU) :=
  execute rom (.call 0xe408 0x9be1) (fun u =>
    execute rom (.rtsX 0) (fun v =>
      execute rom (.rtsX 0) post 20 0xe40b v 0 [0])
      16 0x9be1 u 0 []) 22 pc t 0 []

def probeResult (s : CPU) (index dx column row tile : Byte) : CPU :=
  let t := ((s.store 4 index).store 5 ((s.ram 0x86)+dx))
  let u := ((t.store 7 5).store 6 column).store 2 row
  let w := (u.store 3 tile).store 4 12
  {w with a := tile, y := index, zero := false, carry := true, negative := false}

def sub (rom : ROM) (pc : Nat) (x : Byte) (post : CPU → Bool) (t : CPU) :=
  execute rom (.rtsX x) post 10 pc t x []

def go (rom : ROM) (pc : Nat) (x : Byte) (site dest : Nat) (post : CPU → Bool) (t : CPU) :=
  execute rom (.call site dest) post 16 pc t x []

def hitHead (rom : ROM) (s : CPU) (post : CPU → Bool) :=
  let head := go rom 0xdf8f 0 0xdf8f 0xdfb0 (fun t =>
    execute rom (.rtsX 0) (sub rom 0xdf92 0 (fun u =>
      execute rom (.before 0xdcf6) post 10 0xdcd8 u 0 [])) 10 0xdfb0 t 0 [])
  go rom 0xdcc1 0 0xdcc1 0xe3e9 (probe rom 0xe3e9
    (go rom 0xdcc4 0 0xdcc6 0xdfa1 (sub rom 0xdfa1 0
      (go rom 0xdcc9 0 0xdcd5 0xdf8f head)))) s

def leftFoot (rom : ROM) (s : CPU) (post : CPU → Bool) :=
  go rom 0xdcf6 0 0xdcfe 0xe3e8 (probe rom 0xe3e8
    (go rom 0xdd01 0 0xdd01 0xdfa1 (sub rom 0xdfa1 0 post))) s

def rightFoot (rom : ROM) (s : CPU) (post : CPU → Bool) :=
  execute rom (.call 0xdd07 0xe3e8) (probe rom 0xe3e8 post) 4 0xdd04 s 0 []

def finish (rom : ROM) (s : CPU) (saved : Byte) (post : CPU → Bool) :=
  let correct := fun t =>
    execute rom (.before 0xdf4b)
      post
      12 0xdd30 t 1 []
  let floor := go rom 0xdd20 1 0xdd2d 0xdebd (sub rom 0xdebd 1 correct)
  let group := go rom 0xdf9a 0 0xdf9a 0xdfb0 (fun t =>
    execute rom (.rtsX 1) (sub rom 0xdf9d 1 floor) 10 0xdfb0 t 0 [])
  if saved = 0 then
    execute rom (.call 0xdd15 0xdfa1)
      (sub rom 0xdfa1 0 (go rom 0xdd18 0 0xdd1d 0xdf9a group)) 10 0xdd0a s 0 [saved]
  else execute rom (.call 0xdd1d 0xdf9a) group 10 0xdd0a s 0 [saved]

def afterHead (s : CPU) (pixel : Nat) :=
  let t := probeResult (embedded s pixel) 14 8 222 144 35
  { (t.store 0xff 2).store 0x9f 1 with a := 1, y := 35, carry := false }

def afterLeft (s : CPU) (pixel : Nat) :=
  { probeResult (afterHead s pixel) 15 3 (if pixel < 477 then 221 else 222)
      160 (if pixel < 477 then 0 else 82) with carry := false, negative := decide (477 ≤ pixel) }

def afterRight (s : CPU) (pixel : Nat) :=
  probeResult (afterLeft s pixel) 16 12 (if pixel < 484 then 222 else 223) 160 82

def afterFeet (s : CPU) (pixel : Nat) :=
  let t := afterRight s pixel
  { ((t.store 0 82).store 1 (afterLeft s pixel).a).store 0 1 with a := 1, y := 12, carry := true }

def bounce (rom : ROM) (s : CPU) (test : Int → Bool) :=
  hitHead rom s fun h ↦ leftFoot rom h fun l ↦ rightFoot rom l fun r ↦ finish rom r l.a
    (fun u => check rom (fun m => test (velocity m).units) 36 0xdf4b u)

def JumpCode (rom : ROM) :=
  ∀ s pixel test, 474 ≤ pixel → pixel ≤ 487 →
    bounce rom (embedded s pixel) test =
    check rom (fun m ↦ test (velocity m).units) 36 0xdf4b (s.store 0 1)

theorem result (impede : ImpedeBlock rom) (s : CPU) (pixel : Nat) (test : Int → Bool) :
    check rom (fun m ↦ test (velocity m).units) 36 0xdf4b (afterFeet s pixel) =
    check rom (fun m ↦ test (velocity m).units) 36 0xdf4b (s.store 0 1) := by
  rw [impede,impede]
  simp [velocity,blockSide,push,write,afterFeet,afterRight,afterLeft,afterHead,
    probeResult,embedded,CPU.store]

theorem reset (code : JumpCode rom) (impede : ImpedeBlock rom)
    (s : CPU) (low : 474 ≤ pixel) (high : pixel ≤ 487) :
    bounce rom (embedded s pixel) (fun v ↦ decide (v ≤ 255)) = true := by
  rw [code s pixel _ low high,
    right_wall impede s (fun _ v _ ↦ decide (v ≤ 255))]
  dsimp only
  split <;> apply decide_eq_true <;> omega

/-- If an air update uses this low ceiling, it cannot supply the
positive speed byte needed to break the grounded bound. -/
theorem noEscape (code : JumpCode rom) (impede : ImpedeBlock rom)
    (s : CPU) (low : 474 ≤ pixel) (high : pixel ≤ 487)
    (out : bounce rom (embedded s pixel) (fun u ↦ decide (u = w)) = true) :
    w ≤ 255 := by
  rw [code s pixel _ low high,
    right_wall impede s (fun _ v _ ↦ decide (v = w))] at out
  dsimp only at out
  split at out <;> rw [decide_eq_true_eq] at out <;> omega

/-- Even allowing free airborne turns it takes more than nine
moves to gain over five pixels. -/
theorem nine (r : Recovery.Trace x b 27 v f) (hi : i ≤ 9) :
    x (b+i) - x b ≤ 1280 := by
  have h := Offsets.charge (Offsets.recovery_window r (k := i) (by omega) (by omega))
  have all : ∀ j : Fin 10,
      640*(j.val : Int) - Offsets.deficit Recovery.limit j.val ≤ 1280 := by decide +kernel
  have value : 640*(i : Int) - Offsets.deficit Recovery.limit i ≤ 1280 := all ⟨i,by omega⟩
  unfold Offsets.lost at h
  omega

/-- The geometry premise covers air calls only. A ground call can
take any controller input admitted by the motion block. -/
theorem underCeiling (code : MotionCode rom) (impede : ImpedeBlock rom)
    (jump : JumpCode rom) (seq : Sequence rom x b v f air)
    (early : x b < 482*256)
    (ceiling : ∀ i < 9, air i = true → ∃ (s : CPU) (pixel : Nat), 474 ≤ pixel ∧
      256*(pixel : Int) ≤ x (b+i+1)+256 ∧
      bounce rom (embedded s pixel) (fun u ↦ decide (u = v (i+1))) = true) :
    FreezeSearch.Protected x b := by
  refine protectedRelease code impede seq ?_ (by omega)
  intro i hi
  cases e : air i with
  | false => exact .inl rfl
  | true =>
    obtain ⟨s,p,low,high,out⟩ := ceiling i hi e
    have limit := nine (seq.trace code impede) (i := i+1) (by omega)
    rw [← Nat.add_assoc] at limit
    exact .inr (noEscape jump impede s low (by omega) out)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.underCeiling
#print axioms Speedrun.Warps.Skid.reset
