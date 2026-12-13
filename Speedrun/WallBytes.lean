import Speedrun.SkidProbe
import Speedrun.SkidScroll

namespace Speedrun.Warps.Skid
open Selector Selector.Background NES

structure WallByteCode (rom : ROM) : Prop where
  scroll : Scroll.Code rom
  probe : ProbeCode rom
  head : HeadCode rom
  wall : ImpedeBlock rom

/-- From the scroll call through a transfer to the wall routine.
Use the actual final RAM observation, with arbitrary input flags and
registers at the wall. No requirement on which side was hit. -/
def WallBytes (rom : ROM) (m n : RAM) :=
  ∃ (probe : RAM) (s : CPU) (es : List Event),
    Scroll.Trace rom 0xb14c m probe ∧
    Path rom 0xdcc1 (es ++ [.transfer 0xdf4b]) ∧
    Effects rom (withHead rom (BlockWrites.Trace rom 0xbced)) es probe s.ram ∧
    ∀ post, check rom post 36 0xdf4b s = post n

theorem WallBytes.keep (code : WallByteCode rom) (path : WallBytes rom m n) :
    m 0x45 = n 0x45 ∧ m 0x705 = n 0x705 ∧ m 0x700 = n 0x700 := by
  obtain ⟨probe,s,es,scroll,flow,steps,wall⟩ := path
  obtain ⟨⟨dir,_⟩,force,saved⟩ := Scroll.stableForce code.scroll scroll
  have head : HeadTrace rom probe s.ram :=
    ⟨es,[],by simpa using flow,steps⟩
  have cell := head.cell code.probe code.head
  have final : s.ram 0x45 = n 0x45 ∧ s.ram 0x705 = n 0x705 ∧ s.ram 0x700 = n 0x700 := by
    let test := fun r : RAM ↦ decide
      (s.ram 0x45 = r 0x45 ∧ s.ram 0x705 = r 0x705 ∧ s.ram 0x700 = r 0x700)
    have ok : check rom test 36 0xdf4b s = true := by
      rw [code.wall]
      simp only [choose]
      repeat' split
      all_goals exact decide_eq_true ⟨rfl,rfl,rfl⟩
    rw [wall] at ok
    exact of_decide_eq_true ok
  exact ⟨dir.trans ((cell _ (by decide) rfl).trans final.1),
    force.trans ((cell _ (by decide) rfl).trans final.2.1),
    saved.trans ((cell _ (by decide) rfl).trans final.2.2)⟩

theorem WallBytes.remainder (code : WallByteCode rom) (path : WallBytes rom m n) :
    (velocity m).units % 256 = (velocity n).units % 256 := by
  have eq := (path.keep code).2.1
  simp only [velocity,Velocity.units,BitVec.val_toFin,eq]
  omega

#print axioms WallBytes.keep
end Speedrun.Warps.Skid

namespace Speedrun.Warps.Skid
open Selector NES

theorem motionDirection (code : MotionCode rom) (s : CPU) (reg : Byte)
    (air : Bool) (buttons : Fin 4)
    (mask : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (cap : (s.ram 0x456).toNat < 128) (test : Byte → Bool) :
    motion rom air s reg (fun m _ ↦ test (m 0x45)) = test (s.ram 0x45) := by
  have move (t : CPU) :
      moveCheck rom t reg (fun m _ ↦ test (m 0x45)) = test (t.ram 0x45) := by
    rw [move_model code.entry code.move]
    unfold finalRAM
    split <;> rfl
  have same (j : Nat) (h : j ≠ 0x33) : facing s.ram air j = s.ram j := by
    unfold facing
    split <;> simp [write,h]
  rw [motion_calls code.calls]
  split
  · dsimp only
    rw [move]
    exact congrArg test (same _ (by decide))
  have mask' : (s.ram 12 &&& facing s.ram air 0x490).toNat = buttons.val := by
    rw [same _ (by decide)]; exact mask
  have cap' : (facing s.ram air 0x456).toNat < 128 := by
    rw [same _ (by decide)]; exact cap
  rw [friction_model code.friction _ buttons _ mask' cap',move]
  exact congrArg test (same _ (by decide))

/-- Read the direction and exit speed only after the wall call.
The memories at the two intervening call boundaries are shared. -/
def MotionWall (rom : ROM) (air : Bool) (s : CPU) (reg : Byte) (dir : Byte) (v : Int) :=
  WallByteCode rom ∧ DirectionBlock rom ∧
  ∃ (t : CPU) (m n : RAM),
    (∀ post : RAM → Bool, motion rom air s reg (fun r _ ↦ post r) = post t.ram) ∧
    (∀ post, run rom (.call 0xb14c 0xaf93) post 7 0xb141 t = post m) ∧
    WallBytes rom m n ∧ n 0x45 = dir ∧ (velocity n).units = v

theorem MotionWall.project (code : MotionCode rom)
    (path : MotionWall rom air s reg dir v)
    (buttons : Fin 4) (mask : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (cap : (s.ram 0x456).toNat < 128) :
    (dir = 3 → s.ram 0x45 = 3) ∧
    motion rom air s reg (fun m _ ↦ decide ((velocity m).units % 256 = v % 256)) = true := by
  obtain ⟨wall,block,t,m,n,travel,update,path,rfl,rfl⟩ := path
  have keep := path.keep wall
  have same : t.ram 0x45 = s.ram 0x45 := by
    have obs := motionDirection code s reg air buttons mask cap (fun d ↦ d == s.ram 0x45)
    rw [travel (fun r ↦ r 0x45 == s.ram 0x45),beq_self_eq_true,beq_iff_eq] at obs
    exact obs
  constructor
  · intro both
    have obs := update (fun r ↦ r 0x45 == 3)
    rw [block,keep.1,both] at obs
    simp [choose,equal,write] at obs
    grind
  have low : t.ram 0x705 = m 0x705 := by
    have obs := update (fun r ↦ r 0x705 == t.ram 0x705)
    rw [block] at obs
    simp [choose,write] at obs
    grind
  rw [travel (fun r ↦ decide ((velocity r).units % 256 = (velocity n).units % 256)),
    decide_eq_true_eq,← path.remainder wall]
  simp only [velocity,Velocity.units,BitVec.val_toFin,low]
  omega

#print axioms MotionWall.project
end Speedrun.Warps.Skid
