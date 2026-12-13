import Speedrun.ModePath
import Speedrun.TopSpan
import Speedrun.CoinPassage

namespace Speedrun.Warps.Skid
open Selector NES

/-- The correction changes X and resets the speed byte. No choice
of side or sign is assumed. Both outcomes preserve the movement state. -/
theorem correctedExit (wall : ImpedeBlock rom) (s : CPU) (out : RAM)
    (exit : ∀ test, check rom test 36 0xdf4b s = test out)
    (changed : coord s.ram ≠ coord out) :
    out 0x1d = s.ram 0x1d ∧ 0 ≤ (velocity out).units ∧ (velocity out).units ≤ 255 := by
  let test := fun m : RAM ↦ decide (m 0x1d = s.ram 0x1d ∧
    (coord m = coord s.ram ∨ (0 ≤ (velocity m).units ∧ (velocity m).units ≤ 255)))
  have seen : test out = true := by
    rw [← exit test,wall]
    have idle (b : Byte) : test (blockSide s.ram b) = true := by
      change decide (s.ram 0x1d = s.ram 0x1d ∧ (coord s.ram = coord s.ram ∨ _)) = true
      simp
    have hit (a b c : Byte) : test (blockSide (push s.ram a b) c) = true := by
      apply decide_eq_true
      refine ⟨rfl,.inr ?_⟩
      change 0 ≤ (0 : Int) + (s.ram 0x705).toNat ∧ (0 : Int) + (s.ram 0x705).toNat ≤ 255
      omega
    simp only [idle,hit,choose,ite_self]
  exact ⟨(of_decide_eq_true seen).1,(of_decide_eq_true seen).2.resolve_left (Ne.symm changed)⟩

structure ReleaseCode (rom : ROM) : Prop where
  mode : ModeCode rom
  modePath : ModePath.Code rom
  entry : FootRoute.EntryCode rom
  route : FootRoute.Code rom
  suffix : FootRoute.Suffix rom
  depth : OffsetCode rom

/-- Link the mode at $DC86 to $DD0A. After that, the checked
instruction paths supply preservation up to the wall return.
On the empty rows, require the observed path to disagree with
a direct return through the empty probes. -/
def ReleaseFoot (rom : ROM) (x v : Int) (state : LowerState) :=
  ∃ (s t u start : CPU) (saved : Byte) (m out : RAM),
    FootRoute.Pair rom s t saved ∧
    (∀ test : RAM → Bool,
      execute rom (.rtsX 0) (fun a ↦ test a.ram) 8 0xe421 t 0 [saved] = test m) ∧
    ModePath.Entry rom start s m ∧
    FootRoute.Path rom 0xdd0a m 0xdf4b u.ram ∧
    (∀ test, check rom test 36 0xdf4b u = test out) ∧
    coord out = x ∧ (velocity out).units = v ∧ coord u.ram < x ∧
    state.y = (out 0xce).toNat ∧ state.vy = out 0x9f ∧ state.mode = out 0x1d ∧
    (∃ before speed frac, 80 ≤ before ∧ before ≤ 176 ∧ (before = 176 → speed ≤ 0) ∧
      HeightSpeed speed frac ∧ VerticalMove rom before (s.ram 0xce).toNat speed frac) ∧
    Background.ProbeTrace rom s.ram u.ram 0xdcf6 ∧
    -40 ≤ signedByte (velocity u.ram).speed ∧
    clearPath rom s (fun z ↦ decide (z ≠ x)) = false ∧
    ((s.ram 0xce).toNat < 112 → ∃ base p,
      coord s.ram / 256 = (p : Nat) ∧ s = clearSetup base p (s.ram 0xce).toNat)

/-- Empty probes at the raw pixel beneath the advancing foot. -/
def EmptyApproach (rom : ROM) (x : Int) :=
  ∀ s p y test, x = (p : Nat)*256 + (x%256) + 256 → 75 ≤ y → y < 112 →
    clearPath rom (clearSetup s p y) test = test (coord (clearSetup s p y).ram)

theorem ReleaseFoot.atPixel (code : PairCode rom) (checks : ReleaseCode rom)
    (gate : FootGate rom) (clear : EmptyApproach rom x) (path : ReleaseFoot rom x v state)
    (right : x < 484*256) :
    FootBand state.y ∧ state.mode ≠ 0 ∧ state.vy.msb = false ∧ 0 ≤ v ∧ v ≤ 255 := by
  obtain ⟨s,t,u,start,saved,m,out,pair,ret,mode,route,exit,rfl,rfl,advance,
    height,vy,kind,⟨before,speed,frac,lo,hi,support,bound,move⟩,probes,range,seen,empty⟩ := path
  have returned := correctedExit code.wall u out exit (by omega)
  have moving := mode.moving checks.mode checks.modePath
  obtain ⟨pcs,entry,ok⟩ := checks.route
  have kept := (route.keep ok entry
    ⟨fun h ↦ absurd h (by decide),fun h ↦ absurd h (by decide)⟩).1 0x1d (by decide)
  have direct : FootRoute.Passage rom (packedY s.ram) (verticalSpeed s.ram)
      (packedY out) (verticalSpeed out) := by
    refine ⟨s,t,u,saved,m,rfl,rfl,pair,ret,route,?_⟩
    rw [exit]
    simp
  obtain ⟨sign,depth,yEq,vEq⟩ := direct.result checks.entry checks.route checks.suffix code.wall
  have down : 0 ≤ verticalSpeed out := vEq.symm ▸ sign.down gate
  have offset := depth.band checks.depth
  have bounds := move.bounds code.gravity (by omega) hi bound
  have low : 112 ≤ (s.ram 0xce).toNat := by
    apply Nat.le_of_not_gt
    intro early
    obtain ⟨base,p,pixel,setup⟩ := empty early
    have same := (probes.keep code.probe (.inr rfl)).1
    have pos := impede_position code.wall u range (fun z ↦ decide (z = coord out))
    rw [exit,decide_eq_decide] at pos
    have pos := pos.mp rfl
    have eq : coord u.ram + 256 = coord out := by
      unfold collisionCorrection at pos
      repeat' split at pos <;> omega
    have raw : clearPath rom (clearSetup base p (s.ram 0xce).toNat)
        (fun z ↦ decide (z ≠ coord out)) = false :=
      congrArg (fun t ↦ clearPath rom t (fun z ↦ decide (z ≠ coord out))) setup.symm |>.trans seen
    rw [clear base p _ _ (by omega) (by omega) early,← setup] at raw
    exact (decide_eq_false_iff_not.mp raw) (by omega)
  have nonneg : ∀ b : Byte, 0 ≤ signedByte b.toFin → b.msb = false := by decide
  refine ⟨?_,?_,?_,returned.2⟩
  · unfold FootBand
    unfold packedY at yEq offset
    by_cases grounded : before = 176
    · have := bounds.2.2.2 (support grounded)
      omega
    omega
  · rw [kind,returned.1,← kept]
    exact moving
  rw [vy]
  unfold verticalSpeed at down
  exact nonneg _ (by omega)

theorem ReleaseFoot.result (code : PairCode rom) (checks : ReleaseCode rom)
    (gate : FootGate rom) (clear : TopGeometry rom) (path : ReleaseFoot rom x v state) :
    474*256 ≤ x → x < 484*256 →
    FootBand state.y ∧ state.mode ≠ 0 ∧ state.vy.msb = false ∧ 0 ≤ v ∧ v ≤ 255 := by
  intro left right
  refine path.atPixel code checks gate ?_ right
  intro s p y test pos lo hi
  rw [clear.feet s p y test (by omega) (by omega) (by omega) (by omega),ite_eq_left hi]

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ReleaseFoot.result
