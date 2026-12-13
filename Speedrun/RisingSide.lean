import Speedrun.RisingGain
import Speedrun.CoastGravity
import Speedrun.CoastSide

namespace Speedrun.Warps.Skid
open Selector NES

/-- After metatile classification the carry and the sign of the
vertical speed gate the foot transfer. -/
def FootGate (rom : ROM) :=
  ∀ s : CPU, execute rom (.before 0xdd26) (fun _ ↦ true) 4 0xdd20 s 0 [] =
    choose s.carry false (choose (s.ram 0x9f).msb false true)

def FootPass (rom : ROM) (v : Int) :=
  ∃ s : CPU, verticalSpeed s.ram = v ∧
    execute rom (.before 0xdd26) (fun _ ↦ true) 4 0xdd20 s 0 [] = true

theorem FootPass.down (gate : FootGate rom) (foot : FootPass rom v) : 0 ≤ v := by
  obtain ⟨s,rfl,seen⟩ := foot
  rw [gate] at seen
  have sign : ∀ b : Byte, b.msb = false → 0 ≤ signedByte b.toFin := by decide +kernel
  have := sign (s.ram 0x9f) (by simp [choose] at seen; grind)
  unfold verticalSpeed
  omega

/-- A side correction. If both left probes pass, follow the right
iteration to the actual wall call. The RAM need not be a fixed map. -/
def SidePass (rom : ROM) (raw finish : Int) (s : CPU) :=
  ∃ u : CPU, coord u.ram = raw ∧ 256 ≤ raw ∧
    -40 ≤ signedByte (velocity u.ram).speed ∧
    check rom (fun m ↦ decide (coord m = finish)) 36 0xdf4b u = true ∧
    (leftPass rom s (fun m ↦ m 0 == 1) = false ∨
      ∃ m, (∀ test, leftPass rom s test = test m) ∧ Side.Route rom 0xdd66 m u.ram)

theorem SidePass.left {raw finish : Int} (wall : ImpedeBlock rom) (side : Side.Code rom)
    (path : SidePass rom raw finish s) (gain : raw < finish) :
    finish = raw+256 ∧ leftPass rom s (fun m ↦ m 0 == 1) = false := by
  obtain ⟨u,rfl,margin,range,seen,pass⟩ := path
  rw [impede_position wall u range (fun z ↦ decide (z = finish)),decide_eq_true_eq] at seen
  have bound : coord u.ram < 16777216 := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units]
    omega
  have required : u.ram 0 ≠ 1 ∧ finish = coord u.ram + 256 := by
    simp only [collisionCorrection,beq_iff_eq] at seen
    repeat' split at seen
    all_goals constructor <;> first | assumption | omega
  refine ⟨required.2,?_⟩
  rcases pass with stop | ⟨m,run,route⟩
  · exact stop
  rw [run,beq_eq_false_iff_ne]
  exact fun h ↦ required.1 (Side.keep side route h)

/-- The horizontal and vertical bounds refer to the same jump entry.
Classify forward corrections only up to the first possible descent. -/
structure RiseStart (rom : ROM) (x raw : Nat → Int) (j a b : Nat) (cpu : CPU) : Prop where
  impact : ImpactRun rom x j a (cpu.ram 0x700)
  low : (cpu.ram 0x700).toNat < 25
  cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256
  calls : RiseCalls rom x raw a (riseCount (cpu.ram 0x700) j a b)
  dry : cpu.ram 0x704 = 0
  free : cpu.ram 0x1d ≠ 3
  pressed : Selector.launch cpu.ram = true

structure RisePath (rom : ROM) (x raw : Nat → Int) (j a b : Nat)
    (cpu : CPU) (side : Nat → CPU) : Prop extends RiseStart rom x raw j a b cpu where
  paths : ∀ i < riseCount (cpu.ram 0x700) j a b, raw i < x (a+1+i+1) →
    ∃ (out : RAM) (v : Nat → Int),
    (∀ post, Selector.run rom (.before 0xb51c) post 80 0xb450 cpu = post out) ∧
    v 0 = verticalSpeed out ∧
    (∀ k < a+1+i-j, v (k+1) ≤ v k + (if k = 0 then out 0x709 else out 0x70a).toNat) ∧
    (FootPass rom (v (a+1+i-j)) ∨ SidePass rom (raw i) (x (a+1+i+1)) (side i))

theorem RisePath.left (tree : JumpTree rom) (gate : FootGate rom)
    (wall : ImpedeBlock rom) (loop : Side.Code rom)
    (path : RisePath rom x raw j a b cpu side)
    (h : i < riseCount (cpu.ram 0x700) j a b) (gain : raw i < x (a+1+i+1)) :
    x (a+1+i+1) = raw i + 256 ∧ leftPass rom (side i) (fun m ↦ m 0 == 1) = false := by
  obtain ⟨out,v,entry,init,steps,paths⟩ := path.paths i h gain
  rcases paths with foot | collision
  · have down := foot.down gate
    have time := path.impact.time
    unfold riseCount at h
    have ages : ((cpu.ram 0x700).toNat < 16 → a+1+i-j < 10) ∧
        a+1+i-j < 12 ∧ a+1+i-j ≤ b-j := by split at h <;> omega
    have up := launchRising (age := a+1+i-j) tree cpu out path.dry path.free path.pressed
      entry path.low v init steps ages.1 (fun _ ↦ ages.2.1)
    omega
  exact collision.left wall loop gain

theorem RisePath.required (motion : MotionCode rom) (tree : JumpTree rom)
    (gate : FootGate rom) (wall : ImpedeBlock rom) (loop : Side.Code rom)
    (path : RisePath rom x raw j a b cpu side) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b) :
    ∃ i < riseCount (cpu.ram 0x700) j a b, raw i < x (a+1+i+1) ∧
      leftPass rom (side i) (fun m ↦ m 0 == 1) = false := by
  obtain ⟨i,h,gain⟩ :=
    path.impact.correction motion start opening candidate path.cap path.low path.calls
  exact ⟨i,h,gain,(path.left tree gate wall loop h gain).2⟩

theorem RisePath.cover (tree : JumpTree rom) (gate : FootGate rom)
    (wall : ImpedeBlock rom) (loop : Side.Code rom)
    (path : RisePath rom x raw j a b cpu side)
    (clear : ∀ i < riseCount (cpu.ram 0x700) j a b, raw i < x (a+1+i+1) →
      leftPass rom (side i) (fun m ↦ m 0 == 1) = true) :
    RiseCoverage rom x a b := by
  refine ⟨path.cap,j,_,raw,path.impact,path.low,path.calls,fun i h ↦ Int.le_of_not_gt ?_⟩
  intro gain
  have := clear i h gain
  rw [(path.left tree gate wall loop h gain).2] at this
  contradiction

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.RisePath.required
#print axioms Speedrun.Warps.Skid.RisePath.cover
