import Speedrun.RecoveryCPU
import Speedrun.Impede
import Speedrun.FourTwo

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel

/-- A single movement call. The supplied RAM is at the start of
horizontal motion, after animation, with the raw direction and the
filtered friction input distinguished. A later intervention may
cancel the movement and reset the speed byte. -/
def Call (rom : ROM) (i : Nat) (x y v w : Int) (face next : Nat) (air : Bool) :=
  ∃ (s : CPU) (reg : Byte) (f : Frame) (pad : Input) (buttons : Fin 4),
    f.Ready ∧ f.velocity.units = v ∧ f.face = face ∧ (i = 0 → f.moving = 2) ∧
    velocity s.ram = f.base pad ∧ (s.ram 0x33).toNat = face ∧
    (s.ram 12).toNat = pad.mask.val ∧ (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    s.ram 0x70e = 0 ∧ coord s.ram = x ∧ 128*256 ≤ x ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    (256 ≤ v → limits s.ram = physics false (f.mode pad) f.fast false f.turn) ∧
    pad.air = air ∧
    motion rom pad.air s reg (fun r _ ↦ decide
      ((r 0x33).toNat = next ∧
       ((coord r = y ∧ (velocity r).units = w) ∨ (y ≤ x ∧ w ≤ 255)))) = true

/-- A low-speed turn away from Right resets the speed byte. Raw
motion permits at most 228 units, a later intervention up to 255. -/
theorem Call.details (code : MotionCode rom) (call : Call rom i x y v w face next air) :
    (256 ≤ v → v < 2816 → face = 1 → next ≠ 1 → w ≤ 255) ∧
    Recovery.Step v w face next ∧ y - x ≤ max 0 (16*(w/256)) ∧
    (air = false ∨ w ≤ 255 → i = 0 → 0 ≤ v → v ≤ 255 → w ≤ 456) ∧
    (air = false ∨ w ≤ 255 → 256 ≤ v → v < 2816 → next ≠ 1 → w ≤ 456 ∨ (face ≠ 1 ∧ w ≤ v)) := by
  obtain ⟨s,reg,f,pad,buttons,ready,rfl,rfl,left,speed,faceEq,raw,filter,spring,
    start,margin,land,table,rfl,observed⟩ := call
  obtain ⟨z,step,ground,turn,result⟩ :=
    motion_recovery code s reg f pad ready speed faceEq raw buttons filter spring land table
  unfold coord at observed start
  rw [result (fun p u g ↦ decide (g = next ∧
    ((p = y ∧ u.units = w) ∨ (y ≤ x ∧ w ≤ 255)))),decide_eq_true_eq,start] at observed
  obtain ⟨rfl,(⟨rfl,rfl⟩|⟨back,reset⟩)⟩ := observed
  · refine ⟨fun p l r a ↦ Int.le_trans (turn p l r a) (by decide),step,?_,?_,?_⟩
    · have minSpeed : -32768 ≤ z.units := by
        simp only [Velocity.units,signedByte]
        split <;> omega
      omega
    · intro early zero lo hi
      rcases early with g | slow
      · exact (ground g).first lo hi (left zero)
      · omega
    · intro early pos low away
      rcases early with g | slow
      · exact (ground g).skid pos low away
      · omega
  · refine ⟨by omega,?_,by omega,by omega,by omega⟩
    constructor <;> intros <;> omega

theorem Call.bounds (code : MotionCode rom) (call : Call rom i x y v w face next air) :
    Recovery.Step v w face next ∧ y - x ≤ max 0 (16*(w/256)) ∧
    (air = false ∨ w ≤ 255 → i = 0 → 0 ≤ v → v ≤ 255 → w ≤ 456) ∧
    (air = false ∨ w ≤ 255 → 256 ≤ v → v < 2816 → next ≠ 1 → w ≤ 456 ∨ (face ≠ 1 ∧ w ≤ v)) :=
  (call.details code).2

/-- One observed push followed by 27 movement calls. Across calls
we require continuity only of position, packed velocity and facing.
The selector and animation entry conditions are local to each call. -/
structure Sequence (rom : ROM) (x : Nat → Int) (b : Nat)
    (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) : Prop where
  push : ∃ s : CPU, -40 ≤ signedByte (velocity s.ram).speed ∧ (velocity s.ram).units ≤ 255 ∧
    check rom (fun m ↦ decide (coord m = x b ∧ (velocity m).units = v 0 ∧ m 0x785 = 16))
      36 0xdf4b (s.store 0 2) = true
  calls : ∀ i < 27, Call rom i (x (b+i)) (x (b+i+1)) (v i) (v (i+1)) (f i) (f (i+1)) (air i)

theorem Sequence.start (impede : ImpedeBlock rom) (seq : Sequence rom x b v f air) :
    0 ≤ v 0 ∧ v 0 ≤ 255 := by
  obtain ⟨s,range,slow,seen⟩ := seq.push
  rw [left_push impede s range slow (fun p u t ↦ decide (p = x b ∧ u = v 0 ∧ t = 16)),
      decide_eq_true_eq] at seen
  have start := seen.2.1
  omega

theorem Sequence.trace (code : MotionCode rom) (impede : ImpedeBlock rom)
    (seq : Sequence rom x b v f air) : Recovery.Trace x b 27 v f :=
  ⟨(seq.start impede).2,fun i hi ↦ (Call.bounds code (seq.calls i hi)).1,
    fun i hi ↦ (Call.bounds code (seq.calls i hi)).2.1⟩

theorem Sequence.run (code : MotionCode rom) (impede : ImpedeBlock rom)
    (seq : Sequence rom x b v f air)
    (ground : ∀ i < 9, air i = false ∨ v (i+1) ≤ 255) : Run x b v f := by
  have data := fun i hi ↦ (Call.bounds code (seq.calls i hi)).2.2
  have start := seq.start impede
  exact ⟨seq.trace code impede,
    (data 0 (by decide)).1 (ground 0 (by decide)) rfl start.1 start.2,
    fun i hi ↦ (data i (by omega)).2 (ground i hi)⟩

theorem protectedRelease (code : MotionCode rom) (impede : ImpedeBlock rom)
    (seq : Sequence rom x b v f air)
    (ground : ∀ i < 9, air i = false ∨ v (i+1) ≤ 255) (early : x b ≤ 1265*256) :
    FreezeSearch.Protected x b :=
  ⟨early,v,f,seq.run code impede ground⟩

/-- A faster split must include a release that either exceeds
the position limit or escapes with a positive speed byte in the air.
The conclusion quantifies over all matching call sequences. -/
theorem airborne (code : MotionCode rom) (impede : ImpedeBlock rom)
    (path : FourTwo.Search ticks count x)
    (card : Card 19 4 (542 + ticks + 48 + 27 + 48) elapsed) (fast : elapsed < 1891) :
    count = 1 ∧ ∃ a b, 50 ≤ a ∧ b+21+6+475 ≤ ticks ∧ FreezeSearch.Target x a b ∧
      (x b ≤ 1265*256 → ∀ v f air, Sequence rom x b v f air →
        ∃ i < 9, air i = true ∧ 256 ≤ v (i+1)) := by
  obtain ⟨one,a,b,start,finish,target,fail⟩ := FourTwo.threat path card fast
  refine ⟨one,a,b,start,finish,target,?_⟩
  intro low v f air seq
  apply Classical.byContradiction
  intro none
  refine fail (protectedRelease code impede seq ?_ low)
  intro i hi
  cases eq : air i with
  | false => exact .inl rfl
  | true =>
    have : ¬ 256 ≤ v (i+1) := fun h ↦ none ⟨i,hi,eq,h⟩
    exact .inr (by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.airborne
#print axioms Speedrun.Warps.Skid.protectedRelease
