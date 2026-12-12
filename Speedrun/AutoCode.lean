import Speedrun.AutoPipe
import Speedrun.MotionCap

namespace Speedrun.Warps.Intro.Auto
open NES Selector

/-- Grounded, dry, facing right. The mask has already been set
by the automatic controller. The absolute speed byte still refers
to the previous movement, before the side-pipe speed override. -/
structure Entry (s : Walk) (m : RAM) : Prop where
  ground : m 0x1d = 0
  land : m 0x74e ≠ 0
  engine : m 14 = 7
  mask : m 12 = BitVec.ofNat 8 s.buttons.val
  ab : m 10 = 0
  timer : m 0x783 = 0
  running : m 0x703 = 0
  absolute : m 0x700 = ⟨s.v.speed⟩
  face : m 0x33 = 1
  dir : m 0x45 = if s.moving then 1 else 0

def Walk.table (s : Walk) := physics false .walk false true (!s.moving)

def selected (s : Walk) (m : RAM) :=
  both (equal (m 0x783) 0)
    (both (equal (m 0x450) ⟨s.table.left⟩)
    (both (equal (m 0x456) ⟨s.table.right⟩)
    (both (equal (m 0x702) (BitVec.ofNat 8 s.table.adder))
      (equal (m 0x701) (BitVec.ofNat 8 (s.table.adder/256))))))

theorem selection {rom : ROM} (code : Selector.Selector rom) (s : Walk) (ok : s.ready)
    (cpu : CPU) (e : Entry s cpu.ram) :
    check rom (selected s) 48 0xb51c cpu = true := by
  have slow : ¬ (33 : Byte) ≤ cpu.ram 0x700 := by
    rw [e.absolute,BitVec.le_def]
    change ¬ 33 ≤ s.v.speed.val
    have := ok.1
    omega
  apply code cpu.ram cpu.a cpu.y cpu.zero cpu.carry cpu.negative e.land
    false false (!s.moving)
  · simp only [e.ground,e.ab,e.timer]
    generalize cpu.ram 12 = b
    generalize cpu.ram 0x45 = d
    simp
  · simp only [e.running,slow]; simp
  · rw [e.face,e.dir]
    cases s.moving <;> decide
  · simp only [e.ground,e.ab,e.timer]
    simp
  · rfl
  · rw [e.engine]; rfl
  · unfold Walk.table; cases s.moving <;> rfl
  · unfold Walk.table; cases s.moving <;> rfl

def animated (s : Walk) (m : RAM) :=
  both (equal (m 0x703) 0) (both (equal (m 0x45) 1)
    (both (equal (m 0x57) ⟨s.base.speed⟩) (equal (m 0x705) ⟨s.base.force⟩)))

theorem animate {rom : ROM} (code : Animation rom) (s : Walk) (ok : s.ready)
    (cpu : CPU) (e : Entry s cpu.ram)
    (pad : cpu.ram 0x6fc = cpu.ram 12) (v : velocity cpu.ram = s.base) :
    check rom (animated s) 30 0xb58f cpu = true := by
  have slow : ¬ (28 : Byte) ≤ cpu.ram 0x700 := by
    rw [e.absolute,BitVec.le_def]
    change ¬ 28 ≤ s.v.speed.val
    have := ok.1
    omega
  have speed : cpu.ram 0x57 = ⟨s.base.speed⟩ := BitVec.eq_of_toFin_eq (congrArg Velocity.speed v)
  have force : cpu.ram 0x705 = ⟨s.base.force⟩ := BitVec.eq_of_toFin_eq (congrArg Velocity.force v)
  apply code cpu.ram cpu.a cpu.y cpu.zero cpu.carry cpu.negative
  · simp only [ite_eq_right slow,e.running,ite_self]
  · rw [e.face,e.dir,pad,e.mask]
    cases m : s.moving
    · obtain ⟨off,zero,_⟩ := ok.2 m
      rw [e.absolute,zero]
      simp [Walk.buttons,Walk.right,off]
    · simp
  · rw [speed,pad,e.mask,e.dir]
    cases m : s.moving
    · obtain ⟨off,zero,_⟩ := ok.2 m
      simp [Walk.base,off,zero]
    · unfold Walk.buttons
      cases s.right <;> simp
  · rw [force,pad,e.mask,e.dir]
    cases m : s.moving
    · obtain ⟨off,_,zero⟩ := ok.2 m
      simp [Walk.base,off,zero]
    · unfold Walk.buttons
      cases s.right <;> simp

/-- Entry to the horizontal calls after animation. -/
structure MotionEntry (s : Walk) (m : RAM) : Prop where
  x : position m = s.x
  initial : velocity m = s.base
  buttons : (m 12 &&& m 0x490).toNat = s.buttons.val
  spring : m 0x70e = 0
  params : selected s m = true

theorem horizontal {rom : ROM} (code : MotionCode rom) (s : Walk)
    (cpu : CPU) (e : MotionEntry s cpu.ram) (x : Byte) (post : Walk → Bool) :
    motion rom false cpu x (fun r _ => post (s.finish (position r) (velocity r))) =
      post s.step := by
  have p := e.params
  simp only [selected,both,equal,Bool.and_eq_true,beq_iff_eq] at p
  obtain ⟨_,l,r,lo,hi⟩ := p
  have cap : (cpu.ram 0x456).toNat < 128 := by rw [r]; exact (by decide : 12 < 128)
  have table : limits cpu.ram = s.table := by
    unfold limits
    rw [l,r,lo,hi]
    unfold Walk.table
    cases s.moving <;> rfl
  rw [motion_result code false cpu x s.buttons e.buttons cap
      (fun a b => post (s.finish a b))]
  simp only [nextSpeed,Bool.false_eq_true,false_and,↓reduceIte,e.initial,e.x,
    e.spring,table,PlayerX.playerMove]
  rfl

/-- Populate the caller's fields for the three fragment entries.
Any unrelated RAM, registers and flags may vary from call to call.
The selector and animation checks validate the values passed on. -/
def prepare (s : Walk) (cpu : CPU) : CPU :=
  let m := s.moving
  let b := BitVec.ofNat 8 s.buttons.val
  let t := (((cpu.store 0x1d 0).store 0x74e 1).store 14 7).store 12 b
  let u := (((t.store 10 0).store 0x783 0).store 0x703 0).store 0x700 ⟨s.v.speed⟩
  let w := ((u.store 0x33 1).store 0x45 (if m then 1 else 0)).store 0x6fc b
  let z := (w.store 0x57 ⟨s.base.speed⟩).store 0x705 ⟨s.base.force⟩
  let r := ((z.store 0x6d ⟨s.x.page⟩).store 0x86 ⟨s.x.pixel⟩).store 0x400 ⟨s.x.fraction⟩
  (r.store 0x490 255).store 0x70e 0

def applyTable (s : Walk) (cpu : CPU) :=
  let t := (cpu.store 0x450 ⟨s.table.left⟩).store 0x456 ⟨s.table.right⟩
  (t.store 0x701 (BitVec.ofNat 8 (s.table.adder/256))).store 0x702 (BitVec.ofNat 8 s.table.adder)

def call (rom : ROM) (s : Walk) (cpu : CPU) (post : Walk → Bool) :=
  let a := prepare s cpu
  let b := applyTable s a
  check rom (selected s) 48 0xb51c a && check rom (animated s) 30 0xb58f b &&
    motion rom false (b.store 0x45 1) 0 (fun r _ => post (s.finish (position r) (velocity r)))

structure Code (rom : ROM) : Prop where
  selector : Selector.Selector rom
  animation : Animation rom
  motion : MotionCode rom

theorem call_eq {rom : ROM} (code : Code rom) (s : Walk) (ok : s.ready)
    (cpu : CPU) (post : Walk → Bool) : call rom s cpu post = post s.step := by
  let a := prepare s cpu
  let b := applyTable s a
  have ea : Entry s a.ram := by constructor <;> first | rfl | exact (by decide : (1 : Byte) ≠ 0)
  have eb : Entry s b.ram := by constructor <;> first | rfl | exact (by decide : (1 : Byte) ≠ 0)
  have ec : MotionEntry s (b.store 0x45 1).ram := by
    constructor
    · rfl
    · rfl
    · change (BitVec.ofNat 8 s.buttons.val &&& 255).toNat = _
      unfold Walk.buttons
      cases s.right <;> rfl
    · rfl
    · simp only [selected,both,equal,Bool.and_eq_true,beq_iff_eq]
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  dsimp only [call]
  rw [selection code.selector s ok a ea,animate code.animation s ok b eb rfl rfl,
    horizontal code.motion s _ ec 0 post]
  rfl

def calls (rom : ROM) (states : Nat → CPU) (s : Walk) : Nat → Bool
  | 0 => s.done
  | n+1 => !s.done && call rom s (states n) (fun t => calls rom states t n)

theorem calls_eq {rom : ROM} (code : Code rom) (states : Nat → CPU) (n : Nat)
    (s : Walk) (ok : s.ready) : calls rom states s n = first s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [calls,call_eq code s ok,first,ih s.step (s.preserved ok)]

theorem exact_exit {rom : ROM} (code : Code rom) (states : Nat → CPU) (n : Nat) :
    calls rom states start n = true ↔ n = 334 := by
  rw [calls_eq code states n start (ready 0)]
  constructor
  · intro hit
    obtain ⟨done,prev⟩ := (first_iff _ _).mp hit
    have lo := walk_time done
    have endStep := ((first_iff _ _).mp duration).1
    apply Classical.byContradiction
    intro ne
    have := prev 334 (by omega)
    simp [endStep] at this
  · rintro rfl
    exact duration

end Speedrun.Warps.Intro.Auto
#print axioms Speedrun.Warps.Intro.Auto.exact_exit
#print axioms Speedrun.Warps.Intro.Auto.selection
#print axioms Speedrun.Warps.Intro.Auto.horizontal
