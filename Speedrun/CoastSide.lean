import Speedrun.SideRoute
import Speedrun.CoastColumns
import Speedrun.SkidJump

namespace Speedrun.Warps.Skid
open Selector NES

/-- Small player at pixel 469 with the coin removed. Only overwrite
the seven tiles of column 29 between the ceiling and the floor. -/
def sideSetup (s : CPU) (y : Nat) : CPU :=
  let t := ((s.store 0x6d 1).store 0x86 213).store 0xce (BitVec.ofNat 8 y)
  let a := (((t.store 0xeb 14).store 0x61d 0).store 0x62d 0).store 0x63d 0
  (((a.store 0x64d 0).store 0x65d 0).store 0x66d 0).store 0x67d 0

/-- From side-loop entry through both left probes, stopping on
re-entry for the right probes. An earlier exit fails the test. -/
def leftPass (rom : ROM) (s : CPU) (test : RAM → Bool) :=
  go rom 0xdd5e 0 0xdd73 0xe3ec (probe rom 0xe3ec
    (go rom 0xdd76 0 0xdd92 0xe3ec (probe rom 0xe3ec fun u ↦
      execute rom (.before 0xdd66) (fun t ↦ test t.ram) 5 0xdd95 u 0 []))) s

def SideCode (rom : ROM) :=
  Side.Code rom ∧
  (∀ s y (test : Byte → Bool), 72 ≤ y → y ≤ 183 → leftPass rom (sideSetup s y) (fun m ↦ test (m 0)) = test 1) ∧
  ∀ s : CPU, ∀ test : Byte → Bool,
    execute rom (.before 0xdf4b) (fun t ↦ test (t.ram 0)) 4 0xdd3d s 1 [] =
      test (s.ram 0x45)

/-- At a stationary drift step on pixel 469, allow a direct return,
the foot transfer with movement direction Right, or a side collision.
If the left probes finish, trace the second iteration to the wall call. -/
def CoastContact (rom : ROM) (x y : Int) :=
  x = y ∨ ∃ u : CPU, coord u.ram = x ∧ signedByte (velocity u.ram).speed = 0 ∧
    check rom (fun m ↦ decide (coord m = y)) 36 0xdf4b u = true ∧
    ((∃ t : CPU, t.ram 0x45 = 1 ∧ execute rom (.before 0xdf4b)
        (fun w ↦ w.ram 0 == u.ram 0) 4 0xdd3d t 1 [] = true) ∨
     ∃ s h, 72 ≤ h ∧ h ≤ 183 ∧
       (leftPass rom (sideSetup s h) (fun _ ↦ true) = false ∨
       ∃ m, (∀ test, leftPass rom (sideSetup s h) test = test m) ∧ Side.Route rom 0xdd66 m u.ram))

theorem CoastContact.noPush (wall : ImpedeBlock rom) (side : SideCode rom)
    (obs : CoastContact rom x y) (_pixel : x/256 = 469) : y ≠ x + 256 := by
  rcases obs with rfl | ⟨u,pos,speed,hit,origin⟩
  · omega
  have dir : u.ram 0 = 1 := by
    rcases origin with ⟨t,right,run⟩ | ⟨s,h,lo,hi,exit⟩
    · rw [side.2.2 t (fun b ↦ b == u.ram 0),right,beq_iff_eq] at run
      exact run.symm
    rcases exit with stopped | ⟨m,run,path⟩
    · have := side.2.1 s h (fun _ ↦ true) lo hi
      exact absurd this (by rw [stopped]; decide)
    apply Side.keep side.1 path
    have ok := side.2.1 s h (fun b ↦ b == 1) lo hi
    simpa [run] using ok
  rw [impede_position wall u (by omega) (fun j ↦ decide (j = y)),decide_eq_true_eq,
    speed,pos,dir] at hit
  simp [collisionCorrection] at hit
  omega

theorem excludeCoast469 (code : MotionCode rom) (wall : ImpedeBlock rom)
    (schedule : FourSlip x a b) (start : 50 ≤ a) (finish : b ≤ 549)
    (fast : HighRecovery rom v f air)
    (u : Nat → Int) (saved : Nat → Byte) (fly : Nat → Bool) (raw : Nat → Byte)
    (initial : 0 ≤ u 0 ∧ u 0 ≤ 255) (eq : u 12 = v 0)
    (moves : ∀ i < 12, DriftMotion rom (u i) (u (i+1)) (saved i) (saved (i+1)) (fly i) (raw i))
    (pos : ∀ i < 12, DriftPosition rom (x (a+1+i)) (x (a+1+i+1)) (u i) (fly i) (raw i))
    (release : AirSelection rom (saved 12) (v 1))
    (side : SideCode rom) (hit : x (a+1)/256 = 469)
    (contacts : ∀ i ≤ 4, x (a+1+i) = x (a+1) →
      CoastContact rom (x (a+1+i)) (x (a+1+i+1))) : False := by
  have crossing := (coastColumns code wall schedule start finish fast u saved fly raw
    initial eq moves pos release).2 0 (by decide)
  obtain ⟨i,_,early,atStart,push⟩ := crossing
  simp at atStart
  exact (contacts i early atStart).noPush wall side (by rw [atStart,hit]) push

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.excludeCoast469
#print axioms Speedrun.Warps.Skid.CoastContact.noPush
