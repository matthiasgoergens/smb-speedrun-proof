import Speedrun.SkidJump
import Speedrun.FallLaunch

namespace Speedrun.Warps.Skid
open Selector NES World11.Bonus

/-- The left foot sees a cleared tile in column 29, the right
foot a solid brick in column 30. The last row needs the coin gone. -/
def bandFloor (s : CPU) (pixel y : Nat) : CPU :=
  let a := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (pixel-256))).store 0xeb 14
  let b := (a.store 0xce (BitVec.ofNat 8 y)).store 0x70e 0
  (b.store (leftCell y) 0).store (leftCell y + 1) 0x52

/-- From the feet through the down-pipe test and the two speed
stores, stopping at the start of the side probes. -/
def bandStop (rom : ROM) (s : CPU) (test : Byte → Byte → Bool) :=
  let done := fun u ↦ execute rom (.before 0xdd5e)
    (fun t ↦ test (t.ram 0x9f) (t.ram 0x433)) 8 0xdd50 u 1 []
  let snap := go rom 0xdd47 1 0xdd4d 0xdee8 (sub rom 0xdee8 1 done)
  let spring := go rom 0xdec4 1 0xdec4 0xdedd (sub rom 0xdedd 1 (sub rom 0xdec7 1 snap))
  let land := go rom 0xdd30 1 0xdd44 0xdec4 spring
  let floor := go rom 0xdd20 1 0xdd2d 0xdebd (sub rom 0xdebd 1 land)
  let group := go rom 0xdf9a 0 0xdf9a 0xdfb0 (fun t ↦
    execute rom (.rtsX 1) (sub rom 0xdf9d 1 floor) 10 0xdfb0 t 0 [])
  leftFoot rom s fun l ↦ rightFoot rom l fun r ↦
    execute rom (.call 0xdd15 0xdfa1)
      (sub rom 0xdfa1 0 (go rom 0xdd18 0 0xdd1d 0xdf9a group)) 10 0xdd0a r 0 [l.a]

def BandCode (rom : ROM) :=
  ∀ s pixel y test, 468 ≤ pixel → pixel ≤ 476 → 128 ≤ y → y ≤ 164 → y%16 ≤ 4 →
    bandStop rom (bandFloor s pixel y) test =
      choose (s.ram 0x9f).msb false
        (choose (equal (mask (s.ram 0x0b) 4) 0) (test 0 0) (test 0 0))

/-- The pre-probe X can lie anywhere between the exit X and
one pixel beyond the start X. This allows a right-wall setback
but excludes a net retreat caused by a left-wall push. -/
def LandingTrace (rom : ROM) (start finish y v : Int) :=
  ∃ (s : CPU) (pixel : Nat), finish ≤ 256*(pixel : Int)+255 ∧
    256*(pixel : Int) ≤ start+256 ∧ (s.ram 0x9f).msb = false ∧
    (bandStop rom (bandFloor s pixel (y/256).toNat) (fun _ _ ↦ true) = false ∨
     bandStop rom (bandFloor s pixel (y/256).toNat)
       (fun b f ↦ decide (256*signedByte b.toFin + (f.toNat : Int) = v)) = true)

theorem LandingTrace.stop {finish : Int} (code : BandCode rom) (obs : LandingTrace rom start finish y v)
    (left : 468*256 ≤ finish) (right : start < 476*256)
    (low : 117*256 ≤ y) (high : y < 176*256) (window : y%4096 < 1280) : v = 0 := by
  obtain ⟨s,pixel,lo,hi,down,seen⟩ := obs
  have eq := fun test ↦ code s pixel (y/256).toNat test
    (by omega) (by omega) (by omega) (by omega) (by omega)
  simp [eq,down,choose,signedByte] at seen
  omega

def flightPhase (hold delay a i : Nat) :=
  (launch hold).after (delay+(i-(a+1)))

/-- At advancing probes the player is descending through the four
foot bands. At an interruption inside a landing window, test whether
the predicted speed can survive the foot routine. -/
structure ContinuousFall (rom : ROM) (x : Nat → Int) (a b hold delay : Nat) (offset : Int) : Prop where
  advance : ∀ i, a+1 ≤ i → i < b → x i < x (i+1) →
    let s := flightPhase hold delay a i
    0 ≤ s.v ∧ 1280 ≤ (256*offset+s.y)%4096 ∧
      117*256 ≤ 256*offset+s.y ∧ 256*offset+s.y < 176*256
  pause : ∀ i, a+4 ≤ i → i ≤ a+8 → i < b → x (i+1) ≤ x i →
    let s := flightPhase hold delay a i
    (256*offset+s.y)%4096 < 1280 →
      LandingTrace rom (x i) (x (i+1)) (256*offset+s.y) s.v

theorem noContinuousFirstWall (code : MotionCode rom) (wall : ImpedeBlock rom)
    (index : Index.Code rom bg hs pcs) (floor : BandCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air)
    (calls : ∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1)))
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (lo : 1 ≤ hold) (hi : hold ≤ 32) (flight : ContinuousFall rom x a b hold delay offset) :
    ¬ FirstWall rom x b v f air := by
  intro hit
  obtain ⟨clock,_,loss,t,start,finish,_,stuck,window,location,others⟩ :=
    flightFirstWall code wall index room short endpt candidate opening seq hit calls lo hi delay offset
      (fun i l h adv ↦ by
        obtain ⟨down,band,_⟩ := flight.advance i l h adv
        exact ⟨down,band⟩)
  have prev := flight.advance (t-1) (by omega) (by omega) (by
    have step := others (t-1) (by omega) (by omega) (by omega)
    omega)
  have next := flight.advance (t+1) (by omega) (by omega) (by
    have step := others (t+1) (by omega) (by omega) (by omega)
    omega)
  let q := flightPhase hold delay a
  have before : q t = (q (t-1)).step := by
    unfold q flightPhase
    rw [show delay+(t-(a+1)) = delay+(t-1-(a+1))+1 by omega,Flight.after_add]
    rfl
  have after : q (t+1) = (q t).step := by
    unfold q flightPhase
    rw [show delay+(t+1-(a+1)) = delay+(t-(a+1))+1 by omega,Flight.after_add]
    rfl
  have pos : 0 < (q t).v := by
    have down : 0 ≤ (q (t-1)).v := prev.1
    rw [before]
    simp only [Flight.step]
    repeat' split <;> omega
  have bound (i : Nat) (l : a+1 ≤ i) (h : i ≤ b) :
      x b - x i ≤ 256*((b : Int)-i) := by
    suffices aux : ∀ j, i ≤ j → j ≤ b → x j - x i ≤ 256*((j : Int)-i) from
      aux b h (by omega)
    intro j time last
    induction time with
    | refl => simp
    | @step j prev ih =>
      change i ≤ j at prev
      have := ih (by omega)
      have := (calls j (by omega) last).cap code index
      rw [Nat.succ_eq_add_one]
      omega
  have enough := bound (t+1) (by omega) (by omega)
  unfold slip at loss
  have low : 117*256 ≤ 256*offset+(q (t-1)).y := prev.2.2.1
  have high : 256*offset+(q (t+1)).y < 176*256 := next.2.2.2
  rw [after] at high
  simp only [Flight.step] at high
  have lower : 117*256 ≤ 256*offset+(q t).y := by
    have down : 0 ≤ (q (t-1)).v := prev.1
    rw [before]
    simp only [Flight.step]
    omega
  have obs := flight.pause t start finish (by omega) stuck window
  have zero : (q t).v = 0 := obs.stop floor (by omega) (location left right).2 lower
    (by change 256*offset+(q t).y < _; omega) window
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.noContinuousFirstWall
