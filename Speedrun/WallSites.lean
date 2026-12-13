import Speedrun.ReplayApproach

namespace Speedrun.Warps.Skid.PadMotion.Sites
open Selector Selector.Background

/-- The coin exit at $DD1A is reachable without going through the feet.
It cannot continue to the wall. -/
def inside (side : Bool) (p : Nat) : Bool :=
  if side then 0xdd5e ≤ p && p ≤ 0xde02
  else (0xdcf6 ≤ p && p ≤ 0xdd41 && p != 0xdd1a) || p == 0xdf4b

def entry (side : Bool) := if side then 0xdd5e else 0xdcf6

def edge (p : Nat) (e : Event × Nat) : Bool :=
  (e.1 != .call 0xdf4b || inside true p) &&
  [true,false].all fun side ↦
    !inside side e.2 || e.2 == entry side || inside side p

def valid (rom : ROM) (p : Nat) :=
  match decode rom p with
  | .edges xs => xs.all (edge p)
  | .ret => true
  | .unknown => false

def Code (rom : ROM) :=
  ∃ pcs, certificate rom pcs = true ∧ pcs.all (valid rom) = true

/-- Follow the caller and matched subroutine effects up to the RAM
seen by the wall handler. The final opcode determines which probe
entry is inspected. No branch classification is supplied at entry. -/
inductive Walk (rom : ROM) (inspect : Bool → RAM → RAM → Prop) :
    Nat → RAM → List Event → Bool → RAM → Prop where
  | jump : Walk rom inspect 0xdf4b m [.transfer 0xdf4b] false m
  | call : outside p = false → decode rom p = .edges xs → (.call 0xdf4b,q) ∈ xs →
      Walk rom inspect p m [.call 0xdf4b] true m
  | next : outside p = false → decode rom p = .edges xs → (e,q) ∈ xs → quiet e = true →
      Index.action rom m t e → Walk rom inspect q t es side u →
      (q = entry side → inspect side t u) → Walk rom inspect p m (e::es) side u

def Checked (rom : ROM) (inspect : Bool → RAM → RAM → Prop)
    (m : RAM) (es : List Event) (n : RAM) :=
  ∃ (side : Bool) (u : CPU), Walk rom inspect 0xdc64 m es side u.ram ∧
    ∀ test, check rom test 36 0xdf4b u = test n

private theorem follow (path : Background.Path rom p es) (safe : Safe es)
    (run : Index.Execution rom es m n) (hit : ReachesWall es) :
    ∃ (side : Bool) (u : CPU), Walk rom (fun _ _ _ ↦ True) p m es side u.ram ∧
      ∀ test, check rom test 36 0xdf4b u = test n := by
  induction safe generalizing p m with
  | done => simp [ReachesWall] at hit
  | wall =>
    cases path with
    | step inner dec mem _ =>
      cases run with
      | step act rest =>
        cases rest
        simp only [Index.action,Index.invoke,↓reduceIte] at act
        obtain ⟨u,rfl,out⟩ := act
        exact ⟨true,u,.call inner dec mem,out⟩
  | @exit a _ =>
    have : a = 0xdf4b := by symm; simpa [ReachesWall] using hit
    subst a
    cases path with
    | leave =>
      cases run with
      | step act rest =>
        cases rest
        simp only [Index.action,Index.invoke,↓reduceIte] at act
        obtain ⟨u,rfl,out⟩ := act
        exact ⟨false,u,.jump,out⟩
    | step inner dec mem _ =>
      unfold decode at dec
      split at dec <;> cases dec <;> simp at mem
  | @helper e tail ok _ ih =>
    cases path with
    | leave => contradiction
    | step inner dec mem suffix =>
      cases run with
      | step act rest =>
        have nc : e ≠ .call 0xdf4b := by intro h; rw [h] at ok; contradiction
        have nt : e ≠ .transfer 0xdf4b := by intro h; rw [h] at ok; contradiction
        simp [ReachesWall,Ne.symm nc,Ne.symm nt] at hit
        obtain ⟨side,u,walk,out⟩ := ih suffix rest hit
        exact ⟨side,u,.next inner dec mem ok act walk (fun _ ↦ trivial),out⟩

theorem follows (pair : PairCode rom) (collision : Collision rom m n es) (hit : ReachesWall es) :
    Checked rom (fun _ _ _ ↦ True) m es n := by
  obtain ⟨_,_,_,code⟩ := pair.bump.index
  exact follow collision.path (safe code.background collision.path) collision.run hit

#print axioms follows

theorem Walk.locate (sites : Code rom) (pair : PairCode rom)
    (walk : Walk rom inspect 0xdc64 m es side u) (slot : Index.Slot m) :
    EqualMotion m u ∧ ∃ t, EqualMotion t u ∧ inspect side t u := by
  obtain ⟨pcs,cert,checks⟩ := sites
  obtain ⟨_,_,_,idx⟩ := pair.bump.index
  simp only [certificate,Bool.and_eq_true,List.contains_iff_mem] at cert
  have crossing {p xs e q} (mem : p ∈ pcs) (dec : decode rom p = .edges xs) (h : (e,q) ∈ xs) :
      edge p (e,q) = true ∧ validEdge rom pcs (e,q) = true := by
    have ok := List.all_eq_true.mp checks p mem
    have legal := List.all_eq_true.mp cert.2 p mem
    simp only [valid,Background.valid,dec,Bool.and_eq_true] at ok legal
    exact ⟨List.all_eq_true.mp ok _ h,List.all_eq_true.mp legal.2 _ h⟩
  suffices ∀ p m es side u, Walk rom inspect p m es side u → Index.Slot m →
      (outside p = false → p ∈ pcs) →
      EqualMotion m u ∧ (inside side p = true ∨ ∃ t, EqualMotion t u ∧ inspect side t u) by
    obtain ⟨eq,seen⟩ := this _ _ _ _ _ walk slot (fun _ ↦ cert.1)
    exact ⟨eq,seen.resolve_left (by cases side <;> decide)⟩
  intro p m es side u path
  induction path with
  | jump => exact fun _ _ ↦ ⟨.refl _,.inl rfl⟩
  | call inner dec h =>
    intro _ mem
    have ok := (crossing (mem inner) dec h).1
    simp [edge] at ok
    exact ⟨.refl _,.inl ok.1⟩
  | @next p xs e q m t es side u inner dec h quietStep act _ view ih =>
    intro start mem
    obtain ⟨rule,ok⟩ := crossing (mem inner) dec h
    have next : outside q = false → q ∈ pcs := by
      intro insideQ
      have ne : e ≠ .call 0xdf4b := by intro r; rw [r] at quietStep; contradiction
      simpa [validEdge,quietStep,insideQ,ne] using ok
    obtain ⟨same,mid⟩ := ordinary idx start quietStep act
    obtain ⟨eq,seen⟩ := ih mid next
    refine ⟨same.trans eq,?_⟩
    rcases seen with region | found
    · have gate := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp rule).2 side (by cases side <;> simp)
      simp only [region,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at gate
      exact gate.elim (fun h ↦ .inr ⟨t,eq,view h⟩) Or.inl
    exact .inr found

#print axioms Walk.locate

open NES WorldStore

/-- At $DCF6 retain the two CPU returns, including the saved left
tile, and match the transfer to the actual handler RAM. No page,
horizontal coordinate or non-empty read is assumed. -/
def Foot (rom : ROM) (t u : RAM) :=
  ∃ s l r : CPU, s.ram = t ∧ FootBand (t 0xce).toNat ∧
    t 0xeb = 14 ∧ t (leftCell (t 0xce).toNat) = 0 ∧
    (∀ test, leftFoot rom s test = test l) ∧ (∀ test, rightFoot rom l test = test r) ∧
    ∀ test : RAM → Bool, Skid.finish rom r l.a (fun w ↦ test w.ram) = test u

/-- Use the height at the side loop, which may differ from the
height before landing. Match the second iteration to the handler
if the first one ran to completion with selector one. -/
def Flank (rom : ROM) (t u : RAM) :=
  ∃ s : CPU, s.ram = t ∧ 72 ≤ (t 0xce).toNat ∧ (t 0xce).toNat < 184 ∧
    t 0xeb = 14 ∧ t 0x61d = 0 ∧ t 0x62d = 0 ∧ t 0x63d = 0 ∧
    t 0x64d = 0 ∧ t 0x65d = 0 ∧ t 0x66d = 0 ∧ (168 ≤ (t 0xce).toNat → t 0x67d = 0) ∧
    (leftPass rom s (fun m ↦ m 0 == 1) = false ∨
      ∃ m, (∀ test, leftPass rom s test = test m) ∧ Side.Route rom 0xdd66 m u)

def inspect (rom : ROM) (side : Bool) := if side then Flank rom else Foot rom

private theorem column (t : RAM) (lo : 256*256 ≤ coord t) (hi : coord t < 512*256) :
    t 0x6d = 1 ∧ t 0x86 = BitVec.ofNat 8 ((coord t / 256).toNat - 256) := by
  simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin] at *
  constructor <;> rw [← BitVec.toNat_inj] <;> simp <;> omega

theorem Checked.classify (sites : Code rom) (pair : PairCode rom)
    (path : Checked rom (inspect rom) m es n) (slot : Index.Slot m)
    (range : -40 ≤ signedByte (velocity m).speed) (mark : PushMark n)
    (lo : 463*256 ≤ coord n) (hi : coord n < 479*256) :
    FootTransfer rom (coord n / 256 - 1).toNat ∨ ForwardSide rom (coord n) := by
  obtain ⟨side,u,walk,out⟩ := path
  obtain ⟨same,t,eq,view⟩ := walk.locate sites pair slot
  rw [same.speed] at range
  obtain ⟨other,slow⟩ := (wallMark pair.wall u out range).mp mark
  have speed : signedByte (velocity u.ram).speed ≤ 0 := by unfold Velocity.units at slow; omega
  have seen := out (fun r ↦ decide (coord r = coord n))
  have step : coord n = coord u.ram + 256 := by
    rw [impede_position pair.wall u range (fun x ↦ decide (x = coord n))] at seen
    have dir : (u.ram 0 == 1) = false := beq_eq_false_iff_ne.mpr other
    simp only [collisionCorrection,dir,Bool.false_eq_true,↓reduceIte,
      show ¬ 0 < signedByte (velocity u.ram).speed by omega,decide_true,decide_eq_true_eq] at seen
    have bound : 0 ≤ coord u.ram ∧ coord u.ram < 16777216 := by
      simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin]
      omega
    omega
  have raw := eq.pos
  obtain ⟨page,pixel⟩ := column t (by omega) (by omega)
  cases side with
  | false =>
    change Foot rom t u.ram at view
    obtain ⟨s,l,r,rfl,band,size,clear,first,second,done⟩ := view
    left
    rw [show coord n / 256 - 1 = coord s.ram / 256 by omega]
    exact ⟨s,l,r,_,band,page,pixel,size,by simp,clear,first,second,done (fun _ ↦ true)⟩
  | true =>
    change Flank rom t u.ram at view
    obtain ⟨s,rfl,low,high,size,a,b,c,d,e,f,g,trace⟩ := view
    right
    refine ⟨coord s.ram,s,_,by omega,low,high,u,raw.symm,by omega,range,by simpa using seen,?_⟩
    have layout : sideColumn s (coord s.ram / 256).toNat (s.ram 0xce).toNat = s := by
      have height : s.ram 0xce = BitVec.ofNat 8 (s.ram 0xce).toNat := by simp
      unfold sideColumn sideAt
      simp only [sameStore _ _ _ page,sameStore _ _ _ pixel,
        sameStore _ _ _ height,sameStore _ _ _ size,
        sameStore _ _ _ a,sameStore _ _ _ b,sameStore _ _ _ c,sameStore _ _ _ d,
        sameStore _ _ _ e,sameStore _ _ _ f]
      split
      · rfl
      exact sameStore _ _ _ (g (by omega))
    rw [layout]
    exact trace

#print axioms Checked.classify

/-- A competitive replay needs local evidence only if the observed
drift tick reached a marked handler in the relevant window. -/
def Coverage (rom : ROM) (x : Nat → Int) (a : Nat) (guard : DriftGuard) :=
  ∀ i < 6, let j := a+1+i
    x j < 468*256 → x j < x (j+1) → 463*256 ≤ x (j+1) → x (j+1) < 479*256 →
    ∀ m n es, guard j m es n → ReachesWall es → PushMark n → Checked rom (inspect rom) m es n

/-- One direct way to record the relevant paths with the segment. -/
def record (rom : ROM) (x : Nat → Int) (a : Nat) : DriftGuard :=
  fun j m es n ↦ j ≤ a+6 → x j < 468*256 → x j < x (j+1) →
    ReachesWall es → PushMark n → Checked rom (inspect rom) m es n

theorem recorded : Coverage rom x a (record rom x a) := by
  intro i hi j before advance _ _ _ _ _ obs
  exact obs (by omega) before advance

theorem Coverage.geometry {guard : DriftGuard} (sites : Code rom) (pair : PairCode rom)
    (coverage : Coverage rom x a guard) : PushGeometry rom x a guard := by
  intro i hi j before advance lo up m n es collision obs hit mark range exit
  have path := coverage i hi before advance lo up m n es obs hit mark
  rw [← exit] at lo up ⊢
  exact path.classify sites pair collision.slot range mark lo up

#print axioms Coverage.geometry
end Speedrun.Warps.Skid.PadMotion.Sites
