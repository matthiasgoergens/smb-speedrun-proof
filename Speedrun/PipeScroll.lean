import Speedrun.PipeCarry
import Speedrun.MoveModel

namespace Speedrun.Warps.Skid.PipeScroll
open Selector NES

def origin (s : CPU) := 256*(s.ram 0x71a).toNat + (s.ram 0x71c).toNat

/-- Follow the vertical update and its call to ScrollHandler through
the high byte write. Both calls preserve X up to the observation. -/
def run (rom : ROM) (s : CPU) (x : Byte) (post : Nat → Byte → Bool) :=
  execute rom (.call 0xb1e7 0xb200) (fun t ↦
    execute rom .rts (fun u ↦
      execute rom (.call 0xb1ea 0xaf93) (fun v ↦
        execute rom (.before 0xafe2) (fun w ↦ post (origin w) (w.ram 0x6ff))
          38 0xaf93 v x []) 2 0xb1ea u x []) 4 0xb200 t x []) 3 0xb1e5 s x []

def addEdge (s : CPU) (y : Byte) :=
  let lo := arithmetic y (s.ram 0x71c) true false
  let hi := arithmetic (s.ram 0x71a) 0 true lo.2
  256*hi.1.toNat + lo.1.toNat

/-- Symbolic branch tree up to the two camera writes. A blocked
path cannot reach the requested exit in this instruction budget. -/
def branches (s : CPU) (post : Nat → Byte → Bool) :=
  let d := (arithmetic (s.ram 0x6ff) (s.ram 0x3a1) true false).1
  let dec := BitVec.ofNat 8 (d.toNat+255)
  let inc := BitVec.ofNat 8 (dec.toNat+1)
  let slow := BitVec.ofNat 8 (inc.toNat+255)
  let done y := post (addEdge s y) d
  let select y := choose (inv (ge (s.ram 0x755) 112)) (done y) (done d)
  choose (inv (equal (s.ram 0x723) 0)) false
    (choose (inv (ge (s.ram 0x755) 80)) false
      (choose (inv (equal (s.ram 0x785) 0)) false
        (choose dec.msb false (choose (inv (ge inc 2)) (select inc) (select slow)))))

def Code (rom : ROM) : Prop := ∀ s x post, run rom s x post = branches s post

theorem one (code : Code rom) (s : CPU) (x : Byte) (post : Nat → Byte → Bool)
    (dx : s.ram 0x6ff = 1) (platform : s.ram 0x3a1 = 0)
    (lock : s.ram 0x723 = 0) (timer : s.ram 0x785 = 0)
    (screen : 80 ≤ (s.ram 0x755).toNat) (bound : origin s < 65535) :
    run rom s x post = post (origin s + 1) 1 := by
  have advance : addEdge s 1 = origin s + 1 := by
    unfold origin at *
    simp [addEdge,arithmetic,Bool.toNat]
    split <;> omega
  rw [code]
  have gate : ge (s.ram 0x755) 80 = true := by simpa [ge,BitVec.le_def] using screen
  simp only [branches,dx,platform,lock,timer,gate]
  simp [choose,inv,ge,equal,arithmetic]
  exact congrArg (fun e ↦ post e 1) advance

def dispatch (rom : ROM) (move : CPU → Byte → MoveTest → Bool)
    (air : Bool) (s : CPU) (reg : Byte) (post : Int → Byte → Bool) :=
  let pc := if air then 0xb3b3 else 0xb366
  execute rom (.call pc 0xbf09) (fun t ↦
    move t reg (fun m a ↦
      execute rom (.before (pc+6)) (fun u ↦ post (coord u.ram) (u.ram 0x6ff))
        2 (pc+3) { t with ram := m, a := a } reg [])) 2 pc s reg []

def motion (rom : ROM) := dispatch rom (moveCheck rom)

structure Motion (rom : ROM) : Prop where
  entry : MoveEntry rom
  body : MoveBody rom
  calls : ∀ move air s reg post, dispatch rom move air s reg post =
    move s reg (fun m a ↦ post (coord m) a)

/-- Positive subpixel travel through either caller must leave one
in the saved byte if it crosses an integer pixel. The spring bypass
cannot supply such a move. -/
theorem saved (code : Motion rom) (s : CPU) (reg : Byte) (air : Bool)
    (start : coord s.ram = x) (cross : x/256 < y/256) (cap : y-x ≤ 240)
    (inside : 2048 ≤ x)
    (read : motion rom air s reg (fun z d ↦ decide (z = y ∧ d = dx)) = true) :
    dx = 1 := by
  rw [motion,code.calls,move_model code.entry code.body] at read
  by_cases skip : s.ram 0x70e = 0
  case neg =>
    simp only [finalRAM,skip,↓reduceIte,decide_eq_true_eq] at read
    omega
  simp only [finalRAM,skip,↓reduceIte,show (0 : Byte).toFin = 0 by rfl,
    PlayerX.playerMove,decide_eq_true_eq] at read
  let p := position s.ram
  let v := (s.ram 0x57).toFin
  obtain ⟨out,rfl⟩ := read
  have stop : (p.move v).1.position.units = y := by
    simpa [coord,moveOutput,moved,position,write,p,v] using out
  have beginPos : p.position.units = x := start
  obtain ⟨travel,delta⟩ := p.move_correct v
  have speed : -128 ≤ signedByte v ∧ signedByte v ≤ 127 := by
    unfold signedByte
    split <;> omega
  rw [HorizontalPosition.integrate_units] at travel
  have noWrap : p.position.units + 16*signedByte v < 16777216 := by
    have := (p.move v).1.fraction.isLt
    omega
  rw [Int.emod_eq_of_lt (by omega) noWrap] at travel
  apply BitVec.eq_of_toNat_eq
  change (p.move v).2.val = 1
  simp only [PlayerX.position,HorizontalPosition.integrate,
    HorizontalPosition.units] at beginPos delta travel stop
  have val : signedByte (p.move v).2 = 1 := by omega
  unfold signedByte at val
  split at val <;> omega

/-- One uninterrupted final horizontal move, then eight vertical pipe
calls. The observed camera bytes and saved step are linked across
calls. The screen byte represents the stationary player's relative X.
Only a first overrun needs a parser check on the relevant record. -/
structure Trace (rom parser : ROM) (x : Nat → Int) (a b n : Nat)
    (q : Nat → CPU) : Prop where
  entry : x n / 256 ≤ (origin (q 0) : Int) + 111 + x (b+15)/256 - x (a+1)/256
  finalMove : ∃ s reg air, coord s.ram = x (n-1) ∧
    motion rom air s reg (fun z d ↦ decide (z = x n ∧ d = (q 0).ram 0x6ff)) = true
  ready : ∀ i < 8, (q i).ram 0x723 = 0 ∧ (q i).ram 0x785 = 0 ∧
    (q i).ram 0x3a1 = 0 ∧ x n / 256 ≤ (origin (q i) : Int) + ((q i).ram 0x755).toNat
  link : ∀ i < 8, ∃ reg, ∀ post, run rom (q i) reg post = true →
    post (origin (q (i+1))) ((q (i+1)).ram 0x6ff) = true
  initial : PipeWindow.Retained parser (origin (q 0))
  check : ∀ i < 8, origin (q i) ≤ 1216 → 1216 < origin (q (i+1)) →
    ∃ s slot, slot < 6 ∧ PipeWindow.changed parser s (origin (q (i+1))) slot = false

/-- As long as the warp is retained the screen byte cannot be below
132. A crossing therefore forces the next increment, even through
a page carry. The parser only needs to run at the first overrun. -/
theorem steps (code : Code rom) (move : Motion rom) (gate : PipeWindow.Crosses parser)
    (room : FreezeSearch.Room x n count) (path : Trace rom parser x a b n q)
    (cross : x (n-1)/256 < x n/256) (i : Nat) (length : i ≤ 8) :
    PipeWindow.Retained parser (origin (q i)) ∧
    (q i).ram 0x6ff = 1 ∧ origin (q i) = origin (q 0) + i := by
  have pipe := room.pipe
  induction i with
  | zero =>
    obtain ⟨s,reg,air,start,read⟩ := path.finalMove
    have last := room.brake 5 (by decide)
    have len := room.room
    rw [show n-6+5+1 = n by omega,show n-6+5 = n-1 by omega] at last
    have cap : x n - x (n-1) ≤ 240 := last
    exact ⟨path.initial,saved move s reg air start cross cap (by omega) read,rfl⟩
  | succ i ih =>
    obtain ⟨kept,dx,dist⟩ := ih (by omega)
    have bound := PipeWindow.bound gate kept
    obtain ⟨lock,timer,platform,screen⟩ := path.ready i length
    obtain ⟨reg,link⟩ := path.link i length
    have obs := link (fun e d ↦ decide (e = origin (q i) + 1 ∧ d = 1)) (by
      rw [one code _ _ _ dx platform lock timer (by omega) (by omega)]
      simp)
    simp only [decide_eq_true_eq] at obs
    exact ⟨.step kept (by omega) (path.check i length),obs.2,by omega⟩

theorem stationary (code : Code rom) (move : Motion rom) (gate : PipeWindow.Crosses parser)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (budget : PipeBudget x a b n)
    (path : Trace rom parser x a b n q) : x n / 256 ≤ x (n-1) / 256 := by
  apply Int.le_of_not_gt
  intro cross
  have first := carryLimit candidate budget short room.pipe path.entry
  obtain ⟨kept,_,dist⟩ := steps code move gate room path cross 8 (by decide)
  have := PipeWindow.bound gate kept
  omega

def Deadline (x : Nat → Int) (a b n : Nat) :=
  ∀ rom parser q, Code rom → Motion rom → PipeWindow.Crosses parser →
    Trace rom parser x a b n q →
    x n / 256 ≤ x (n-1) / 256 ∧
    384*((b : Int)-a-1) + slip x a b + 640*(576 - (n : Int)) +
      256*(x n / 256 - 1348) ≤ 5808

theorem deadline (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (finish : b+21 ≤ n-6) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (budget : PipeBudget x a b n) : Deadline x a b n := by
  intro rom parser q code move gate path
  have still := stationary code move gate room short candidate budget path
  have price := carryBudget room finish candidate opening
  exact ⟨still,by omega⟩

end Speedrun.Warps.Skid.PipeScroll
#print axioms Speedrun.Warps.Skid.PipeScroll.one
#print axioms Speedrun.Warps.Skid.PipeScroll.saved
#print axioms Speedrun.Warps.Skid.PipeScroll.deadline
