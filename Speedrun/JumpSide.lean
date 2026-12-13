import Speedrun.EarlyTakeoff

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel

/-- Keep the raw result of the horizontal adder before any
correction. Direction, input and animation may change each time. -/
def JumpMotion (rom : ROM) (x raw v w : Int) :=
  ∃ (s : CPU) (reg : Byte) (f : Frame) (pad : Input) (buttons : Fin 4),
    f.Ready ∧ f.velocity.units = v ∧ pad.air = true ∧
    velocity s.ram = f.base pad ∧ (s.ram 0x33).toNat = f.face ∧
    (s.ram 12).toNat = pad.mask.val ∧ (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    s.ram 0x70e = 0 ∧ coord s.ram = x ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    (256 ≤ v → limits s.ram = physics false (f.mode pad) f.fast false f.turn) ∧
    motion rom pad.air s reg (fun m _ ↦ decide (coord m = raw ∧ (velocity m).units = w)) = true

theorem JumpMotion.stripRange (code : MotionCode rom) (path : JumpMotion rom x raw v w)
    (lo : 465*256 ≤ x) (hi : x < 477*256) :
    raw = x + 16*(w/256) ∧ w ≤ max v 0 + 456 ∧ 462*256 ≤ raw ∧ raw ≤ x+640 := by
  obtain ⟨s,reg,f,pad,buttons,ready,rfl,_,speed,face,input,filtered,spring,rfl,
    land,table,seen⟩ := path
  obtain ⟨z,step,_,_,result⟩ :=
    motion_recovery code s reg f pad ready speed face input buttons filtered spring land table
  have limits : -10240 ≤ w ∧ w ≤ 10495 := by
    obtain ⟨p,h,t,_,eq⟩ := land
    have base := f.base_bounded pad ready
    rw [← speed] at base
    obtain ⟨right,range⟩ := nextSpeed_bounded pad.air s buttons base ⟨p,h,false,t,eq⟩
    have obs := seen
    unfold coord at obs
    rw [motion_result code pad.air s reg buttons filtered right
      (fun p v ↦ decide (p.position.units = raw ∧ v.units = w)),decide_eq_true_eq] at obs
    have low : -40 ≤ signedByte (nextSpeed s.ram pad.air buttons).speed := range.1
    have high : signedByte (nextSpeed s.ram pad.air buttons).speed ≤ 40 := range.2
    rw [← obs.2]
    unfold Velocity.units
    omega
  unfold coord at seen
  rw [result (fun p u _ ↦ decide (p = raw ∧ u.units = w)),decide_eq_true_eq] at seen
  obtain ⟨rfl,rfl⟩ := seen
  have := step.gain
  have low : -32768 ≤ z.units := by
    simp only [Velocity.units,signedByte]
    split <;> omega
  unfold coord at *
  omega

theorem JumpMotion.range (code : MotionCode rom) (path : JumpMotion rom x raw v w)
    (lo : 469*256 ≤ x) (hi : x < 476*256) :
    raw = x + 16*(w/256) ∧ w ≤ max v 0 + 456 ∧ 462*256 ≤ raw ∧ raw ≤ x+640 := by
  exact path.stripRange code (by omega) (by omega)

theorem JumpMotion.wide (code : MotionCode rom) (path : JumpMotion rom x raw v w)
    (lo : 469*256 ≤ x) (hi : x < 476*256) (slow : v ≤ 3639) :
    raw = x + 16*(w/256) ∧ w ≤ max v 0 + 456 ∧ 462*256 ≤ raw ∧ raw < 477*256 := by
  obtain ⟨pos,gain,left,_⟩ := path.range code lo hi
  exact ⟨pos,gain,left,by omega⟩

theorem JumpMotion.bounds (code : MotionCode rom) (path : JumpMotion rom x raw v w)
    (lo : 469*256 ≤ x) (hi : x < 474*256) (slow : v ≤ 711) :
    raw = x + 16*(w/256) ∧ w ≤ max v 0 + 456 ∧ 462*256 ≤ raw ∧ raw < 475*256 := by
  obtain ⟨pos,gain,left,_⟩ := path.wide code lo (by omega) (by omega)
  exact ⟨pos,gain,left,by omega⟩

/-- A right-wall collision after the two left probes pass. The selector
at the wall handler is derived from the observed side loop. -/
def JumpSide (rom : ROM) (raw w stop next : Int) (y : Nat) :=
  ∃ (s u : CPU) (m : RAM), coord u.ram = raw ∧ (velocity u.ram).units = w ∧
    (∀ test, leftPass rom (sideColumn s (raw/256).toNat y) test = test m) ∧
    Side.Route rom 0xdd66 m u.ram ∧
    check rom (fun r ↦ decide (coord r = stop ∧ (velocity r).units = next)) 36 0xdf4b u = true

theorem JumpSide.effect (wall : ImpedeBlock rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (strip : StripCode rom) (path : JumpSide rom raw w stop next y)
    (top : 72 ≤ y) (bottom : y < 184)
    (left : 462*256 ≤ raw) (right : raw < 478*256) :
    (w < 0 ∧ stop = raw ∧ next = w) ∨ (0 ≤ w ∧ stop = raw-256 ∧ next = w%256) := by
  obtain ⟨s,u,m,rfl,rfl,seen,route,exit⟩ := path
  have first : leftPass rom (sideColumn s (coord u.ram/256).toNat y) (fun m ↦ m 0 == 1) = true := by
    by_cases early : (coord u.ram/256).toNat < 474
    · exact column s _ _ (by omega) early top bottom
    exact strip s _ _ (by omega) (by omega) top bottom
  rw [seen,beq_iff_eq] at first
  have rightSide := Side.keep loop route first
  have result := right_wall wall u (fun p v _ ↦ decide (p = stop ∧ v = next))
  rw [sameStore u _ _ rightSide,exit] at result
  dsimp only at result
  split at result <;> simp only [eq_comm (a := true),decide_eq_true_eq] at result <;> omega

theorem JumpSide.reset (wall : ImpedeBlock rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (strip : StripCode rom) (path : JumpSide rom raw w stop next y)
    (top : 72 ≤ y) (bottom : y < 184)
    (pos : raw = x + 16*(w/256))
    (left : 462*256 ≤ raw) (right : raw < 478*256) :
    stop ≤ raw ∧ (raw ≤ x+640 → stop ≤ x+384) ∧ (w ≤ 4095 → stop ≤ x-16) ∧ next ≤ 255 := by
  have := path.effect wall loop column strip top bottom left right
  omega

theorem JumpSide.wide (wall : ImpedeBlock rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (strip : StripCode rom) (path : JumpSide rom raw w stop next y)
    (top : 72 ≤ y) (bottom : y < 184)
    (pos : raw = x + 16*(w/256)) (slow : w ≤ 4095)
    (left : 462*256 ≤ raw) (right : raw < 477*256) :
    stop ≤ raw ∧ stop ≤ x-16 ∧ next ≤ 255 := by
  obtain ⟨push,_,back,reset⟩ := path.reset wall loop column strip top bottom pos left (by omega)
  exact ⟨push,back slow,reset⟩

theorem JumpSide.retreat (wall : ImpedeBlock rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (strip : StripCode rom) (path : JumpSide rom raw w stop next y)
    (top : 72 ≤ y) (bottom : y < 184)
    (pos : raw = x + 16*(w/256)) (slow : w ≤ 1167)
    (left : 462*256 ≤ raw) (right : raw < 475*256) :
    stop ≤ raw ∧ stop ≤ x-16 ∧ next ≤ 255 := by
  exact path.wide wall loop column strip top bottom pos (by omega) left (by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.JumpSide.retreat

namespace Speedrun.Warps.Skid
open Selector

/-- A small player approaching the top corner from below the brick. -/
def CornerCode (rom : ROM) :=
  ∀ s p y test, 462 ≤ p → p < 472 → 124 ≤ y → y < 128 →
    emptyHead rom s p y test = test (s.ram 0x9f)

theorem cornerRise (code : CornerCode rom) (lo : 462 ≤ p) (hi : p < 472)
    (low : 124 ≤ y) (top : y < 128)
    (path : ∃ s : CPU, (s.ram 0x9f).msb = true ∧
      emptyHead rom s p y (fun b ↦ b == head) = true) : head.msb = true := by
  obtain ⟨s,up,seen⟩ := path
  rw [code s p y _ lo hi low top,beq_iff_eq] at seen
  exact seen ▸ up

end Speedrun.Warps.Skid
