import Speedrun.RapidWindow
import Speedrun.JumpGate

namespace Speedrun.Warps.Skid.Air
open Selector

abbrev PadTest := Byte → Byte → Byte → Byte → Byte → Byte → Byte → Byte → Bool

def fields (test : PadTest) (m : RAM) :=
  test (m 0x1d) (m 14) (m 0x704) (m 0x70a) (m 0xce) (m 0x416) (m 0x9f) (m 0x433)

def airborne (s : CPU) (slot : Bool) :=
  (s.store 0x704 0).store 0x1d (if slot then 2 else 1)

structure PadCode (rom : ROM) : Prop where
  pad : PadBlock rom
  crouch : CrouchBlock rom
  jump : ∀ s slot test, run rom (.before 0xb51c) (fields test) 80 0xb450 (airborne s slot) =
    fields test (airborne s slot).ram
  select : ∀ s test, check rom (fields test) 48 0xb51c s = fields test s.ram

theorem toSelector_air (code : PadCode rom) (s t u : CPU) (slot : Bool)
    (mode : s.ram 14 ≠ 11) (land : s.ram 0x74e ≠ 0) (test : PadTest) :
    toSelector rom (airborne s slot) t u (fields test) =
      fields test (airborne s slot).ram := by
  have jump (m : RAM) (dry : m 0x704 = 0) (air : m 0x1d = if slot then 2 else 1) :
      run rom (.before 0xb51c) (fields test) 80 0xb450 {u with ram := m} = fields test m := by
    have eq : airborne {u with ram := m} slot = {u with ram := m} := by
      unfold airborne CPU.store
      congr 1
      funext i
      grind
    simpa only [eq] using code.jump {u with ram := m} slot test
  have stage (m : RAM) (dry : m 0x704 = 0) (air : m 0x1d = if slot then 2 else 1) :
      run rom (.call 0xb33b 0xb450) (fun r ↦
        run rom (.before 0xb51c) (fields test) 80 0xb450 {u with ram := r})
        10 0xb329 {t with ram := m} = fields test m := by
    rw [code.crouch]
    simp only [choose]
    repeat' split
    all_goals rw [jump] <;> first | rfl | exact dry | exact air
  unfold toSelector
  rw [prepare_exact code.pad (airborne s slot) mode land]
  simp only [prepare]
  split <;> rw [stage] <;> rfl

#print axioms toSelector_air

def matchesState (m : RAM) : PadTest :=
  fun state engine dry rate y f v r ↦ decide (state = m 0x1d ∧ engine = m 14 ∧
    dry = m 0x704 ∧ rate = m 0x70a ∧ y = m 0xce ∧ f = m 0x416 ∧
    v = m 0x9f ∧ r = m 0x433)

/-- The controller, crouch and jump paths must reach the horizontal
selector, which returns to the dispatch site. -/
def RawPadRun (rom : ROM) (s u : CPU) :=
  ∃ t a b : CPU, toSelector rom s a b (fields (matchesState t.ram)) = true ∧
    check rom (fields (matchesState u.ram)) 48 0xb51c t = true

def PadRun (rom : ROM) (s u : CPU) (slot : Bool) := RawPadRun rom (airborne s slot) u

theorem PadRun.state (code : PadCode rom) (path : PadRun rom s u slot)
    (mode : s.ram 14 ≠ 11) (land : s.ram 0x74e ≠ 0) :
    u.ram 0x1d = (if slot then 2 else 1) ∧ u.ram 14 ≠ 11 ∧ u.ram 0x704 = 0 ∧
    u.ram 0x70a = s.ram 0x70a ∧ packedY u.ram = packedY s.ram ∧
    verticalSpeed u.ram = verticalSpeed s.ram := by
  obtain ⟨t,a,b,jump,select⟩ := path
  rw [toSelector_air code s a b slot mode land] at jump
  rw [code.select] at select
  simp [fields,matchesState,airborne,CPU.store] at jump select
  unfold packedY verticalSpeed
  grind

#print axioms PadRun.state

theorem PadRun.arrival (code : PadCode rom) (path : PadRun rom s u slot)
    (mode : s.ram 14 ≠ 11) (land : s.ram 0x74e ≠ 0) (t : CPU) (drop : Bool)
    (dispatches : dispatch rom u (fun target pair rate dry engine ↦
      decide (target = (if drop then 0xb36d else 0xb376) ∧
        pair = (packedY t.ram,verticalSpeed t.ram) ∧ rate = t.ram 0x70a ∧
        dry = t.ram 0x704 ∧ engine = t.ram 14)) = true) :
    Arrival rom t drop (packedY s.ram) (verticalSpeed s.ram) (s.ram 0x70a).toNat := by
  obtain ⟨state,active,dry,rate,pos,speed⟩ := path.state code mode land
  refine ⟨u,slot,pos,speed,congrArg BitVec.toNat rate,active,dry,?_⟩
  have eq : u.store 0x1d (if slot then 2 else 1) = u := by
    rw [← state]
    unfold CPU.store
    congr 1
    funext i
    split <;> grind
  rwa [eq]

#print axioms PadRun.arrival

/-- Start with a dry airborne state at the saved pad and finish
at the next foot entry. Project only the fields each link uses. -/
def PadFrom (rom : ROM) (s : CPU) (z w : Int) :=
  ∃ (u t b : CPU) (drop : Bool) (x : Byte) (m n : RAM),
    s.ram 14 ≠ 11 ∧ s.ram 0x74e ≠ 0 ∧ RawPadRun rom s u ∧
    dispatch rom u (fun target pair rate dry engine ↦
      decide (target = (if drop then 0xb36d else 0xb376) ∧
        pair = (packedY t.ram,verticalSpeed t.ram) ∧ rate = t.ram 0x70a ∧
        dry = t.ram 0x704 ∧ engine = t.ram 14)) = true ∧
    feed rom drop t x (fun p q f ↦ decide (packedY b.ram = p ∧ verticalSpeed b.ram = q ∧
      b.ram 0x709 = f)) = true ∧
    gravityCall rom b (fun p f a r ↦ decide (256*p.toNat + (f.toNat : Int) = packedY m ∧
      256*NES.signedByte a.toFin + (r.toNat : Int) = verticalSpeed m)) = true ∧
    ToFeet.Path rom 0xb12e m n ∧ packedY n = z ∧ verticalSpeed n = w

def PadStep (rom : ROM) (y v z w : Int) (g : Nat) :=
  ∃ (s : CPU) (slot : Bool), packedY s.ram = y ∧ verticalSpeed s.ram = v ∧
    (s.ram 0x70a).toNat = g ∧ PadFrom rom (airborne s slot) z w

theorem PadStep.project (code : PadCode rom) (path : PadStep rom y v z w g) :
    ToFeet.Step rom y v z w g := by
  obtain ⟨s,slot,rfl,rfl,rfl,u,t,b,drop,x,m,n,mode,land,pad,jump,run,call,tail⟩ := path
  change PadRun rom s u slot at pad
  exact ⟨m,n,⟨t,b,x,drop,pad.arrival code mode land t drop jump,run,call⟩,tail⟩

theorem padContacts (code : PadCode rom) (path : ContactSeries rom x a (PadStep rom)) :
    ContactSeries rom x a (ToFeet.Step rom) := by
  obtain ⟨y,v,z,w,g,source,paths,calls⟩ := path
  exact ⟨y,v,z,w,g,source,paths,fun k h ↦ (calls k h).project code⟩

#print axioms padContacts
end Speedrun.Warps.Skid.Air

namespace Speedrun.Warps.Skid
open Selector

/-- Supply the global route classification with saved-pad paths
instead of a sequence of linked gravity observations. -/
theorem RapidCoverage.ofPad (pad : Air.PadCode rom) (air : Air.Code rom)
    (motion : MotionCode rom) (gravity : PlayerGravity rom) (transit : ToFeet.Code rom)
    (entry : FootRoute.EntryCode rom) (route : FootRoute.Code rom)
    (suffix : FootRoute.Suffix rom) (strip : StripCode rom) (offset : OffsetCode rom)
    (reset : SecondFoot rom x a b ∨
      (463*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧ SecondSlow rom x a b))
    (cap : DriftCapAt x a b) (path : ContactSeries rom x a (Air.PadStep rom)) :
    RapidCoverage rom x a b := by
  have contacts := transitContacts transit air motion gravity (Air.padContacts pad path)
  exact ⟨reset,.inl cap,strip,offset,.inr (.inr ⟨entry,route,suffix,contacts⟩)⟩

#print axioms RapidCoverage.ofPad
end Speedrun.Warps.Skid
