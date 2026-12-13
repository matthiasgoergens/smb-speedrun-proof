import Speedrun.Heat
import Speedrun.SelectorModel

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel

/-- Ground calls run animation before horizontal motion. Air calls
carry the incoming speed and running flag straight through. -/
def BeforeMotion (rom : ROM) (f : Frame) (i : Input) (m : RAM) :=
  if i.air then velocity m = f.velocity ∧ (m 0x703).toNat = f.running
  else ∃ (entry : CPU) (out : RAM), AnimationEntry entry.ram f i ∧
    (∀ post, check rom post 30 0xb58f entry = post out) ∧
    velocity m = velocity out ∧ m 0x703 = out 0x703

/-- Link the selector's four table bytes to horizontal motion. The
selector and ground animation see the same running flag, magnitude,
movement direction and facing. The raw direction controls facing,
while collision masking can change the buttons seen by friction. -/
def Linked (rom : ROM) (v w : Int) (face next : Nat) (hot warm : Bool) :=
  ∃ (f : Frame) (i : Input) (entry : CPU) (out : RAM) (s : CPU) (reg : Byte) (buttons : Fin 4),
    f.Ready ∧ f.velocity.units = v ∧ f.face = face ∧ hot = (f.running != 0) ∧
    SelectorEntry entry.ram f i ∧ entry.ram 0x74e ≠ 0 ∧ entry.ram 14 ≠ 7 ∧
    (∀ post, check rom post 48 0xb51c entry = post out) ∧
    limits s.ram = limits out ∧
    BeforeMotion rom f i s.ram ∧
    (s.ram 0x33).toNat = f.face ∧ (s.ram 12).toNat = i.mask.val ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    motion rom i.air s reg (fun r _ ↦ decide (warm = (r 0x703 != 0) ∧ (r 0x33).toNat = next ∧
      ((velocity r).units = w ∨ w ≤ 255))) = true

theorem selectedTable (select : Selector.Selector rom) (entry : CPU)
    (e : SelectorEntry entry.ram f i) (land : entry.ram 0x74e ≠ 0)
    (normal : entry.ram 14 ≠ 7)
    (run : ∀ post, check rom post 48 0xb51c entry = post out) :
    limits out = physics false (f.mode i) f.fast false f.turn := by
  have h := selector_model select e land normal entry.a entry.y entry.zero entry.carry entry.negative
  dsimp only at h
  rw [run] at h
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨_,left,right,lo,hi⟩ := h
  unfold limits
  rw [left,right,lo,hi]
  cases f.mode i <;> cases f.fast <;> cases f.turn <;> rfl

theorem BeforeMotion.result (animation : Animation rom)
    (small : f.magnitude < 25) (size : f.running < 256) (h : BeforeMotion rom f i m) :
    velocity m = f.base i ∧ (m 0x703).toNat = f.nextRunning i := by
  unfold BeforeMotion at h
  split at h
  · rename_i air
    simpa [Frame.base,Frame.skid,Frame.nextRunning,air] using h
  · rename_i ground
    obtain ⟨entry,out,e,run,eq,flag⟩ := h
    have a := animation_model animation e (by simpa using ground)
      entry.a entry.y entry.zero entry.carry entry.negative
    rw [run] at a
    simp only [both,equal,Bool.and_eq_true,beq_iff_eq] at a
    obtain ⟨running,_,speed,force⟩ := a
    rw [eq,flag,running]
    refine ⟨by unfold velocity; rw [speed,force],?_⟩
    have fit : f.nextRunning i < 256 := by
      unfold Frame.nextRunning
      repeat' split
      all_goals omega
    exact Nat.mod_eq_of_lt fit

theorem Linked.step (code : MotionCode rom) (select : Selector.Selector rom)
    (animation : Animation rom) (h : Linked rom v w face next hot warm)
    (lo : 256 ≤ v) (hi : v < 6400) : HeatStep v w face next hot warm := by
  obtain ⟨f,i,entry,out,s,reg,buttons,ready,rfl,rfl,rfl,e,land,normal,run,table,
    before,faceEq,raw,filter,seen⟩ := h
  have small : f.magnitude < 25 := by unfold Frame.magnitude; omega
  have dir := ready.2 lo
  have size : f.running < 256 := by rw [← e.running]; omega
  obtain ⟨base,running⟩ := before.result animation small size
  rw [selectedTable select entry e land normal run] at table
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [table]
    cases f.mode i <;> simp [physics] <;> decide
  rw [motion_running code i.air s reg buttons filter cap
    (fun _ u d flag ↦ decide (warm = (flag != 0) ∧ d.toNat = next ∧
      (u.units = w ∨ w ≤ 255))),decide_eq_true_eq] at seen
  obtain ⟨rfl,rfl,speed⟩ := seen
  have same : (facing s.ram i.air 0x33).toNat = (f.next i).face := by
    have zero : s.ram 12 = 0 ↔ i.mask.val = 0 := by simp [← BitVec.toNat_inj,raw]
    simp only [facing,Frame.next,zero]
    split <;> assumption
  have warm : (s.ram 0x703 != 0) = (f.nextRunning i != 0) := by
    rw [Bool.eq_iff_iff]
    simp [← BitVec.toNat_inj,running]
  rw [same,warm]
  have coldGain (cold : (f.running != 0) = false) (away : (f.next i).face ≠ 1) :
      w ≤ f.velocity.units + (if f.face = 1 then 152 else 304) := by
    have walk : f.mode i = .walk := by
      unfold Frame.mode
      split
      · simp [show ¬ 25 ≤ f.magnitude by omega]
      split
      · rename_i ground run
        simp [Frame.next,ground,run.1,dir] at away
      rfl
    have fast : f.fast = false := by simp [Frame.fast,cold,show ¬ 33 ≤ f.magnitude by omega]
    have upper : (f.base i).units ≤ f.velocity.units := by
      unfold Frame.base
      split
      · exact Int.le_trans (by decide : (⟨0,0⟩ : Velocity).units ≤ 256) lo
      exact Int.le_refl _
    rcases speed with eq | slow
    · unfold nextSpeed at eq
      split at eq
      · rw [base] at eq
        omega
      rw [base,table,walk,fast] at eq
      have gain := (friction_change (f.base i) .walk false f.turn buttons
        (by decide) (f.base_bounded i ready)).gain
      rw [eq] at gain
      simp [physics,Frame.turn,dir] at gain
      split at gain <;> omega
    · omega
  constructor
  · intro cold
    simp only [Frame.nextRunning,show ¬ 28 ≤ f.magnitude by omega,↓reduceIte]
    repeat' split
    all_goals first | exact cold | decide
  · intro away right
    simp only [Frame.next] at right
    split at right
    · contradiction
    rename_i onGround
    have ground : i.air ≠ true := fun air ↦ onGround (.inl air)
    have rawPad : i.pad % 4 = 1 := by
      unfold Input.mask at right
      split at right <;> simp at right
      exact right
    simp [Frame.nextRunning,ground,dir,rawPad,show i.pad % 128 ≠ 0 by omega,
      show ¬ 28 ≤ f.magnitude by omega]
  · intro cold away
    have := coldGain cold away
    omega
  · intro cold right away
    simpa [right] using coldGain cold away

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.Linked.step
