import Speedrun.SharedExit
import Speedrun.SkidCPU

namespace Speedrun.Warps.Skid.PadMotion
open Selector NES World11.Accel

structure Code (rom : ROM) : Prop where
  pad : PadBlock rom
  crouch : CrouchBlock rom
  jump : JumpGate rom
  select : Selector.Selector rom
  animate : Animation rom

/-- Carry the raw direction, selector outputs and animated speed
into the motion fragment. Position, collision mask and facing come
from the initial RAM. Intervening code is assumed to preserve them. -/
def join (m raw table anim : RAM) : RAM :=
  fun j ↦ if j = 12 then raw j
    else if j = 0x450 ∨ j = 0x456 ∨ j = 0x701 ∨ j = 0x702 then table j
    else if j = 0x57 ∨ j = 0x705 then anim j
    else m j

def before (rom : ROM) (air : Bool) (s : CPU) (post : RAM → Bool) :=
  if air then post s.ram else check rom post 30 0xb58f s

/-- Check the dispatch after the selector, including the early
return at $B33E. Follow JumpEngine up to JMP ($0006), with the
return address of the JSR at $B34E on the data stack. -/
def dispatch (rom : ROM) (s : CPU) (state : Byte) :=
  rom 0x8e16 == 0x6c && rom 0x8e17 == 6 && rom 0x8e18 == 0 &&
  execute rom (.call 0xb34e 0x8e04) (fun t ↦
    execute rom (.before 0x8e16) (fun u ↦
      let target := (u.ram 6).toNat + 256*(u.ram 7).toNat
      match state.toNat with
      | 0 => target == 0xb35a && run rom (.call 0xb35a 0xb58f) (fun _ ↦ true) 1 target u
      | 1 => target == 0xb376
      | 2 => target == 0xb36d
      | _ => false)
      16 0x8e04 t 0 [0x50,0xb3]) 10 0xb33e s 0 []

/-- Execute the pad and jump path and consume the actual table bytes.
The ground animation uses the original speed, pad and direction.
The air path bypasses animation. -/
def play (rom : ROM) (s t u r a h : CPU) (reg : Byte) (post : MoveTest) :=
  toSelector rom s t u (fun raw ↦
    check rom (fun table ↦
      dispatch rom {r with ram := table} (raw 0x1d) &&
      before rom (raw 0x1d != 0) {a with ram := s.ram} (fun anim ↦
        motion rom (raw 0x1d != 0) {h with ram := join s.ram raw table anim} reg post))
      48 0xb51c {r with ram := raw})

private theorem base (code : Animation rom) (s : CPU) (f : Frame)
    (e : Ordinary s.ram f) (speed : velocity s.ram = f.velocity)
    (seen : before rom (readInput s.ram).air s post = true) :
    ∃ anim, velocity anim = f.base (readInput s.ram) ∧ post anim = true := by
  unfold before at seen
  split at seen
  · rename_i air
    exact ⟨s.ram,by simp [Frame.base,Frame.skid,air,speed],seen⟩
  rename_i ground
  have entry : AnimationEntry s.ram f (readInput s.ram) :=
    ⟨e.toShared,rfl,by rw [← speed]; rfl,by rw [← speed]; rfl⟩
  have verified := animation_model code entry (by simpa using ground)
    s.a s.y s.zero s.carry s.negative
  obtain ⟨anim,ok,result⟩ := run_shared verified seen
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨anim,by unfold velocity; rw [ok.2.2.1,ok.2.2.2],result⟩

theorem decoded (code : Code rom) (s t u r a h : CPU) (reg : Byte) (f : Frame)
    (e : Ordinary s.ram f) (speed : velocity s.ram = f.velocity)
    (seen : play rom s t u r a h reg post = true) :
    let i := readInput s.ram
    ∃ m, velocity m = f.base i ∧ limits m = physics false (f.mode i) f.fast false f.turn ∧
      m 0x33 = s.ram 0x33 ∧ (m 12).toNat = i.mask.val ∧ m 0x70e = s.ram 0x70e ∧
      coord m = coord s.ram ∧ motion rom i.air {h with ram := m} reg post = true := by
  let test := agrees (entryImage (prepare s.ram))
  have ok : toSelector rom s t u (observe test) = true := by
    rw [toSelector_exact code.pad code.crouch code.jump s t u test e.engine e.land e.dry e.free]
    simp [observe,test,agrees]
  unfold play at seen
  obtain ⟨raw,matchRam,run⟩ := toSelector_shared ok seen
  obtain ⟨fields,land,normal⟩ := Selector.entry e matchRam
  rw [fields.air] at run
  have verified := selector_model code.select fields land normal r.a r.y r.zero r.carry r.negative
  dsimp only at verified
  obtain ⟨table,bytes,next⟩ := run_shared verified run
  simp only [Bool.and_eq_true] at next
  have next := next.2
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq] at bytes
  obtain ⟨_,left,right,lo,hi⟩ := bytes
  obtain ⟨anim,vel,final⟩ := base code.animate {a with ram := s.ram} f e speed next
  refine ⟨join s.ram raw table anim,vel,?_,rfl,fields.direction,rfl,rfl,final⟩
  change limits table = _
  unfold limits
  rw [left,right,lo,hi]
  cases f.mode (readInput s.ram) <;> cases f.fast <;> cases f.turn <;> rfl

/-- Ordinary dry movement with the saved magnitude and direction
consistent on entry. Every saved pad and collision mask is allowed.
A later collision may cancel progress and clear the speed byte. -/
def Observed (rom : ROM) (x y v w : Int) (face next : Nat) :=
  ∃ (s t u r a h : CPU) (reg : Byte) (f : Frame),
    Ordinary s.ram f ∧ f.Ready ∧ velocity s.ram = f.velocity ∧
    f.velocity.units = v ∧ f.face = face ∧ s.ram 0x70e = 0 ∧
    coord s.ram = x ∧ 128*256 ≤ x ∧
    play rom s t u r a h reg (fun m _ ↦ decide
      ((m 0x33).toNat = next ∧
        ((coord m = y ∧ (velocity m).units = w) ∨ (y ≤ x ∧ w ≤ 255)))) = true

theorem Observed.call (code : Code rom) (obs : Observed rom x y v w face next)
    (later : 0 < i) : ∃ air, Call rom i x y v w face next air := by
  obtain ⟨s,t,u,r,a,h,reg,f,e,ready,speed,rfl,rfl,spring,rfl,left,seen⟩ := obs
  obtain ⟨m,vel,table,dir,raw,free,pos,result⟩ := decoded code s t u r a h reg f e speed seen
  let pad := readInput s.ram
  have bound : (m 12 &&& m 0x490).toNat < 4 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left (by rw [raw]; exact pad.mask.isLt)
  refine ⟨pad.air,{h with ram := m},reg,f,pad,⟨_,bound⟩,ready,rfl,rfl,by omega,
    vel,(congrArg BitVec.toNat dir).trans e.face,raw,rfl,free.trans spring,pos,left,?_,fun _ ↦ table,rfl,result⟩
  refine ⟨f.mode pad,f.fast,f.turn,?_,table⟩
  unfold Frame.mode
  repeat' split
  all_goals decide

#print axioms Observed.call
#print axioms decoded
end Speedrun.Warps.Skid.PadMotion
