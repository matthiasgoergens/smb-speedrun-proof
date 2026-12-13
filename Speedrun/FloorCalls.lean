import Speedrun.FloorFlight
import Speedrun.PlayerGravity
import Speedrun.LaunchBlock

namespace Speedrun.Warps.Skid
open Selector NES World11.Descent World11.Jump

/-- Project a successful jump and subsequent gravity calls onto Y
and speed. Forces use the launch bytes with one release. Require
non-wrapping heights and no intervening changes to the two fields. -/
structure FloorCalls (rom : ROM) (start : RAM) where
  cpu : CPU
  out : RAM
  dry : cpu.ram 0x704 = 0
  free : cpu.ram 0x1d ≠ 3
  pressed : Selector.launch cpu.ram = true
  reached : ∀ post, run rom (.before 0xb51c) post 80 0xb450 cpu = post out
  hold : Nat
  lo : 1 ≤ hold
  hi : hold ≤ 32
  age : Nat
  y : Nat → Int
  v : Nat → Int
  base : y 0 = packedY out
  speed : v 0 = verticalSpeed out
  calls : ∀ i < age, 1280 ≤ y i ∧ y i < 207*256 ∧
    Integrate rom (y i) (v i) (y (i+1)) (v (i+1))
      (if v i < 0 ∧ i < hold then out 0x709 else out 0x70a).toNat
  position : y age = packedY start
  velocity : v age = verticalSpeed start

theorem FloorCalls.project (tree : JumpTree rom) (gravityCode : PlayerGravity rom)
    (f : FloorCalls rom start) :
    let c := launchClass (f.cpu.ram 0x700)
    let s := flight c 0 f.hold f.age
    packedY start = 256 * ((f.out 0xce).toNat : Int) + s.y ∧ verticalSpeed start = s.v := by
  let c := launchClass (f.cpu.ram 0x700)
  let test : LaunchTest := fun frac high low first later ↦
    decide (frac.toNat = 0 ∧ 256 * signedByte high.toFin + (low.toNat : Int) = World11.Jump.launch c ∧
      (first.toNat : Int) = gravity c 0 ∧ (later.toNat : Int) = gravity c 1)
  have ok : initBytes test c = true := by unfold test; cases c <;> decide
  have got := launch_model tree f.cpu f.dry f.free f.pressed test
  rw [f.reached,ok] at got
  obtain ⟨frac,speed,first,later⟩ := of_decide_eq_true got
  have sim (i : Nat) (time : i ≤ f.age) :
      let s := flight c 0 f.hold i
      f.y i = 256 * ((f.out 0xce).toNat : Int) + s.y ∧ f.v i = s.v ∧
      s.hold = f.hold - i ∧ -1280 ≤ f.v i := by
    induction i with
    | zero =>
      have initV : f.v 0 = World11.Jump.launch c := f.speed.trans speed
      simp only [flight,init,f.base,packedY,frac,initV]
      cases c <;> simp [World11.Jump.launch]
    | succ i ih =>
      obtain ⟨pos,vel,held,lo⟩ := ih (by omega)
      obtain ⟨low,high,call⟩ := f.calls i time
      let g := (if f.v i < 0 ∧ i < f.hold then f.out 0x709 else f.out 0x70a).toNat
      have force : (g : Int) = gravity c (if f.v i < 0 ∧ i < f.hold then 0 else 1) := by
        unfold g
        split <;> assumption
      have range : 0 ≤ (g : Int) ∧ (g : Int) ≤ 144 := by
        rw [force]
        cases c <;> simp only [gravity] <;> split <;> omega
      have hi : f.v i < 8192 := by
        rw [vel]
        by_cases quick : c = .fast
        · rw [quick]
          have := (fastFloor f.lo f.hi i).2
          omega
        have := slowFloor quick f.hold i
        omega
      have result : f.y (i+1) = f.y i + f.v i ∧
          f.v (i+1) = (if 1024 ≤ f.v i + g ∧ 128 ≤ (f.v i + g)%256 then 1024 else f.v i + g) := by
        by_cases down : 0 ≤ f.v i
        · exact call.descendExact gravityCode high down (by omega)
        rw [ite_eq_right (by omega : ¬ (1024 ≤ f.v i + g ∧ 128 ≤ (f.v i + g)%256))]
        exact call.rise gravityCode low lo (by omega)
      simp only [flight,step,held,← vel,show 0 < f.hold - i ↔ i < f.hold by omega,← force]
      obtain ⟨a,b⟩ := result
      refine ⟨by omega,b,by omega,?_⟩
      split at b <;> omega
  have final := sim f.age (by omega)
  rw [← f.position,← f.velocity]
  exact ⟨final.1,final.2.1⟩

/-- Above the floor, the launch fraction rules out both six-pixel
crossings. At Y = 176, a fast jump launched at or above pixel 191
cannot still have excess speed and reach 181 on this move. -/
theorem FloorCalls.safe (tree : JumpTree rom) (gravityCode : PlayerGravity rom)
    (f : FloorCalls rom start) (high : (start 0xce).toNat ≤ 176)
    (edge : (start 0xce).toNat = 176 → verticalSpeed start ≤ 1024 ∨
      (launchClass (f.cpu.ram 0x700) = .fast ∧ (f.out 0xce).toNat ≤ 191)) :
    packedY start + verticalSpeed start < 181*256 := by
  obtain ⟨pos,vel⟩ := f.project tree gravityCode
  by_cases above : (start 0xce).toNat < 176
  · apply Int.lt_of_not_ge
    intro deep
    rw [pos,vel] at deep
    have low : packedY start < 176*256 := by unfold packedY; omega
    rw [pos] at low
    have := floorWindows f.lo f.hi f.age _ low deep
    omega
  rcases edge (by omega) with cap|⟨fast,base⟩
  · unfold packedY
    omega
  rw [fast] at pos vel
  have := (fastFloor f.lo f.hi f.age).1
  unfold packedY at *
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.FloorCalls.safe
#print axioms Speedrun.Warps.Skid.FloorCalls.project
