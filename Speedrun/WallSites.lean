import Speedrun.FloorCalls
import Speedrun.ReplayApproach
import Speedrun.FloorStop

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

/-- From the pad frame to the foot entry, project the airborne
dispatch, gravity and scroll path onto the vertical fields. -/
def Descent (rom : ROM) (start t : RAM) :=
  112 ≤ (start 0xce).toNat ∧ (start 0xce).toNat ≤ 176 ∧
  0 ≤ verticalSpeed start ∧ verticalSpeed start < 8192 ∧
  ToFeet.Step rom (packedY start) (verticalSpeed start) (packedY t)
    (verticalSpeed t) (start 0x70a).toNat

theorem Descent.advance (code : DriftCode rom) (motion : Descent rom start t) :
    packedY t = packedY start + verticalSpeed start := by
  obtain ⟨_,high,down,cap,step⟩ := motion
  have update := step.integrate code.passage.transit code.air code.pair.movement code.gravity down cap
  exact (update.descendExact code.gravity (by unfold packedY; omega) down cap).1

/-- Before the floor, reaching 181 needs a six-pixel advance. From
176 the incoming speed must exceed four pixels even with full carry. -/
theorem Descent.deep (code : DriftCode rom) (motion : Descent rom start t)
    (deep : 181 ≤ (t 0xce).toNat) :
    1536 ≤ verticalSpeed start + ((start 0x416).toNat : Int) ∨
      ((start 0xce).toNat = 176 ∧ 1024 < verticalSpeed start) := by
  have eq := motion.advance code
  have high := motion.2.1
  unfold packedY at eq
  omega

/-- The velocity history alone allows a narrow overshoot on a
fast fall. A landing beyond the five-pixel window from above
requires both that overshoot and a high fractional position. -/
theorem Descent.overshoot (code : DriftCode rom) (motion : Descent rom start t)
    (jump : DryHistory rom (verticalSpeed start) (start 0x70a).toNat)
    (support : (start 0xce).toNat = 176 → verticalSpeed start ≤ 1024)
    (deep : 181 ≤ (t 0xce).toNat) :
    (start 0xce).toNat = 175 ∧ 241 ≤ (start 0x416).toNat ∧
    1281 ≤ verticalSpeed start ∧ verticalSpeed start ≤ 1295 ∧
    128 < (start 0x70a).toNat ∧ (t 0xce).toNat = 181 ∧ (t 0x416).toNat ≤ 14 := by
  have pos := motion.advance code
  have height := motion.2.1
  have := motion.deep code deep
  have := jump.tight code.pair.jump code.gravity
  unfold packedY at pos
  omega

def Phase (rom : ROM) (start : RAM) :=
  HeightSpeed (verticalSpeed start) (start 0x416).toNat ∨
    (DryHistory rom (verticalSpeed start) (start 0x70a).toNat ∧
      ((start 0xce).toNat = 175 → (start 0x416).toNat ≤ 240 ∨ (start 0x70a).toNat ≤ 128))

def Height (rom : ROM) (start t : RAM) :=
  (112 ≤ (t 0xce).toNat ∧ (t 0xce).toNat ≤ 180) ∨
    (Descent rom start t ∧ Phase rom start ∧
      ((start 0xce).toNat = 176 → verticalSpeed start ≤ 1024))

/-- Supply the replay's height observation from the jump gate,
intervening gravity calls and final pad-to-foot descent. -/
theorem Descent.fromCalls (code : DriftCode rom) (motion : Descent rom start t)
    (f : FloorCalls rom start)
    (edge : (start 0xce).toNat = 176 → verticalSpeed start ≤ 1024 ∨
      (launchClass (f.cpu.ram 0x700) = .fast ∧ (f.out 0xce).toNat ≤ 191)) :
    Height rom start t := by
  have cap := f.safe code.pair.jump code.gravity motion.2.1 edge
  have eq := motion.advance code
  have minY := motion.1
  have down := motion.2.2.1
  unfold packedY at eq cap
  exact .inl ⟨by omega,by omega⟩

/-- The landing tail may interrupt a free flight. Only the vertical
speed needs to survive from the side entry to the next pad frame. -/
def Settled (rom : ROM) (start : RAM) :=
  ∃ (s : CPU) (x : Byte), execute rom (.before 0xdd5e)
    (fun t ↦ decide (verticalSpeed t.ram = verticalSpeed start)) 8 0xdd50 s x [] = true

def SettleCode (rom : ROM) :=
  ∀ (s : CPU) (x : Byte) (test : Int → Bool), execute rom (.before 0xdd5e)
    (fun t ↦ test (verticalSpeed t.ram)) 8 0xdd50 s x [] = test 0

theorem Descent.landing (code : DriftCode rom) (tail : SettleCode rom)
    (motion : Descent rom start t)
    (history : Settled rom start ∨
      ∃ f : FloorCalls rom start, (start 0xce).toNat < 176 ∨
        (launchClass (f.cpu.ram 0x700) = .fast ∧ (f.out 0xce).toNat ≤ 191)) :
    Height rom start t := by
  rcases history with ⟨s,x,done⟩|⟨f,edge⟩
  · rw [tail s x (fun v ↦ decide (v = verticalSpeed start)),decide_eq_true_eq] at done
    have eq := motion.advance code
    have low := motion.1
    have high := motion.2.1
    unfold packedY at eq
    exact .inl ⟨by omega,by omega⟩
  exact motion.fromCalls code f fun h ↦ .inr (edge.resolve_left (by omega))

#print axioms Descent.landing
#print axioms Descent.fromCalls

theorem Height.bounds (code : DriftCode rom) (h : Height rom start t) :
    112 ≤ (t 0xce).toNat ∧ (t 0xce).toNat ≤ 180 := by
  rcases h with bound|⟨motion,phase,low⟩
  · exact bound
  have eq := motion.advance code
  have minY := motion.1
  have down := motion.2.2.1
  unfold packedY at eq
  refine ⟨by omega,Nat.le_of_not_gt fun high ↦ ?_⟩
  rcases phase with cap|⟨jump,limit⟩
  · have := motion.deep code high
    unfold HeightSpeed at cap
    omega
  have := motion.overshoot code jump low high
  omega

/-- Allow any fractional take-off. For a fast flight the launch
pixel must be 7 modulo 8 to skip the landing window from above. -/
theorem Descent.clean (code : DriftCode rom) (motion : Descent rom start t)
    (jump : DryHistory rom (verticalSpeed start) (start 0x70a).toNat)
    (support : (start 0xce).toNat = 176 → verticalSpeed start ≤ 1024)
    (flight : 128 < (start 0x70a).toNat →
      ∃ (hold n : Nat) (pixel frac : Int), 1 ≤ hold ∧ hold ≤ 32 ∧
        pixel%8 ≠ 7 ∧ 0 ≤ frac ∧ frac < 256 ∧
        packedY start = 256*pixel + frac + ((World11.Bonus.launch hold).after n).y ∧
        verticalSpeed start = ((World11.Bonus.launch hold).after n).v) :
    (t 0xce).toNat ≤ 180 := by
  apply Nat.le_of_not_gt
  intro deep
  obtain ⟨y,_,_,_,fast,_⟩ := motion.overshoot code jump support deep
  obtain ⟨hold,n,pixel,frac,lo,hi,aligned,l,u,pos,v⟩ := flight fast
  have bound := fastNoSkip lo hi n pixel frac aligned l u
  dsimp only at bound
  rw [← pos, ← v] at bound
  have eq := motion.advance code
  unfold packedY at eq bound
  omega

#print axioms Descent.clean
#print axioms Descent.deep
#print axioms Descent.overshoot

/-- At $DCF6 retain the two CPU returns, including the saved left
tile, and match the transfer to the actual handler RAM. No page,
horizontal coordinate or non-empty read is assumed. -/
def Foot (rom : ROM) (t u : RAM) :=
  ∃ s l r : CPU, s.ram = t ∧
    t 0xeb = 14 ∧
    (∀ test, leftFoot rom s test = test l) ∧ (∀ test, rightFoot rom l test = test r) ∧
    ∀ test : RAM → Bool, Skid.finish rom r l.a (fun w ↦ test w.ram) = test u

/-- Use the height at the side loop, which may differ from the
height before landing. Match the second iteration to the handler
if the first one ran to completion with selector one. -/
def Flank (rom : ROM) (t u : RAM) :=
  ∃ s : CPU, s.ram = t ∧ 72 ≤ (t 0xce).toNat ∧ (t 0xce).toNat < 184 ∧
    t 0xeb = 14 ∧ sidePickup rom s = false ∧
    (leftPass rom s (fun m ↦ m 0 == 1) = false ∨
      ∃ m, (∀ test, leftPass rom s test = test m) ∧ Side.Route rom 0xdd66 m u)

structure Surface (rom : ROM) : Prop extends Tiles rom where
  stop : FloorStopCode rom
  gap : GapCode rom

/-- Only request the previous foot call for a descent which
already starts on the floor line. No tile value is required. -/
def ApproachHeight (rom : ROM) (start t : RAM) :=
  Height rom start t ∨
    (Descent rom start t ∧
      ((start 0xce).toNat < 176 → Phase rom start ∨ Nonempty (FloorCalls rom start)) ∧
      ((start 0xce).toNat = 176 →
        DryHistory rom (verticalSpeed start) (start 0x70a).toNat ∧ Prior rom start t))

/-- If the current foot branch reached the handler below the
landing window, the current tile cannot be empty. The same floor
then stopped the prior descent, contradicting the required speed. -/
theorem ApproachHeight.bounds (code : DriftCode rom) (tiles : Surface rom)
    (hist : Draw.HistoryTo rom 11 s.ram)
    (page : s.ram 0x6d = 1) (pixel : s.ram 0x86 = BitVec.ofNat 8 (p-256))
    (lo : 462 ≤ p) (hi : p < 468) (size : s.ram 0xeb = 14)
    (height : ApproachHeight rom start s.ram)
    (call : feet rom s (fun _ ↦ true) = true) :
    112 ≤ (s.ram 0xce).toNat ∧ (s.ram 0xce).toNat ≤ 180 := by
  rcases height with seen|⟨motion,above,edge⟩
  · exact seen.bounds code
  have top := motion.2.1
  by_cases high : (start 0xce).toNat < 176
  · rcases above high with phase|calls
    · exact Height.bounds code (.inr ⟨motion,phase,by omega⟩)
    obtain ⟨flight⟩ := calls
    exact (motion.fromCalls code flight (by omega)).bounds code
  obtain ⟨jump,prior⟩ := edge (by omega)
  have cap := jump.tight code.pair.jump code.gravity
  have eq := motion.advance code
  have down := motion.2.2.1
  unfold packedY at eq
  refine ⟨by omega,Nat.le_of_not_gt fun deep ↦ ?_⟩
  rcases hist.cell tiles.layout (i := 11) (v := 84) (by decide) (by decide) rfl with empty|solid
  · change s.ram 0x68d = 0 at empty
    have fail := tiles.gap s p (s.ram 0xce).toNat lo hi deep (by omega)
    have y : s.ram 0xce = BitVec.ofNat 8 (s.ram 0xce).toNat := by simp
    unfold atProbe at fail
    simp only [sameStore _ _ _ page,sameStore _ _ _ pixel,sameStore _ _ _ size,
      sameStore _ _ _ y,sameStore _ _ _ empty,call] at fail
    contradiction
  have := prior.stops tiles.stop solid
  omega

#print axioms ApproachHeight.bounds

def inspect (rom : ROM) (start : RAM) (side : Bool) (t u : RAM) :=
  Buffer rom t ∧ (if side then Flank rom t u else ApproachHeight rom start t ∧ Foot rom t u)

private theorem column (t : RAM) (lo : 256*256 ≤ coord t) (hi : coord t < 512*256) :
    t 0x6d = 1 ∧ t 0x86 = BitVec.ofNat 8 ((coord t / 256).toNat - 256) := by
  simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin] at *
  constructor <;> rw [← BitVec.toNat_inj] <;> simp <;> omega

theorem Checked.classify (sites : Code rom) (tiles : Surface rom) (code : DriftCode rom)
    (path : Checked rom (inspect rom start) m es n) (slot : Index.Slot m)
    (range : -40 ≤ signedByte (velocity m).speed) (mark : PushMark n)
    (lo : 463*256 ≤ coord n) (hi : coord n < 469*256) :
    FootTransfer rom (coord n / 256 - 1).toNat ∨ ForwardSide rom (coord n) := by
  have pair := code.pair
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
  obtain ⟨buffer,view⟩ := view
  have hist := buffer.history (by omega)
  have lower : 462 ≤ (coord t / 256).toNat := by omega
  have upper : (coord t / 256).toNat < 468 := by omega
  cases side with
  | false =>
    change ApproachHeight rom start t ∧ Foot rom t u.ram at view
    obtain ⟨height,s,l,r,rfl,size,first,second,done⟩ := view
    have height := height.bounds code tiles hist page pixel lower upper size (by
      rw [feet,first,second]
      exact done (fun _ ↦ true))
    obtain ⟨band,clear⟩ := tiles.band hist page pixel lower upper size height first second
      (done (fun _ ↦ true))
    left
    rw [show coord n / 256 - 1 = coord s.ram / 256 by omega]
    exact ⟨s,l,r,_,band,page,pixel,size,by simp,clear,first,second,done (fun _ ↦ true)⟩
  | true =>
    change Flank rom t u.ram at view
    obtain ⟨s,rfl,low,high,size,continues,trace⟩ := view
    right
    refine ⟨coord s.ram,s,_,by omega,low,high,u,raw.symm,by omega,range,by simpa using seen,?_⟩
    rw [tiles.left hist page pixel lower upper size high continues]
    exact trace

#print axioms Checked.classify

/-- A competitive replay needs local evidence only if the observed
drift tick reached a marked handler in the relevant window. -/
def Coverage (rom : ROM) (x : Nat → Int) (a : Nat) (frames : Nat → CPU) (guard : DriftGuard) :=
  ∀ i < 6, let j := a+1+i
    x j < 468*256 → x j < x (j+1) → 463*256 ≤ x (j+1) → x (j+1) < 469*256 →
    ∀ m n es, guard j m es n → ReachesWall es → PushMark n → Checked rom (inspect rom (frames j).ram) m es n

/-- One direct way to record the relevant paths with the segment. -/
def record (rom : ROM) (x : Nat → Int) (a : Nat) (frames : Nat → CPU) : DriftGuard :=
  fun j m es n ↦ j ≤ a+6 → x j < 468*256 → x j < x (j+1) →
    ReachesWall es → PushMark n → Checked rom (inspect rom (frames j).ram) m es n

theorem recorded : Coverage rom x a frames (record rom x a frames) := by
  intro i hi j before advance _ _ _ _ _ obs
  exact obs (by omega) before advance

theorem Coverage.geometry {guard : DriftGuard} (sites : Code rom) (tiles : Surface rom)
    (code : DriftCode rom) (coverage : Coverage rom x a frames guard) : PushGeometry rom x a guard := by
  intro i hi j before advance lo up m n es collision obs hit mark range exit
  have path := coverage i hi before advance lo up m n es obs hit mark
  rw [← exit] at lo up ⊢
  exact path.classify sites tiles code collision.slot range mark lo up

#print axioms Coverage.geometry
end Speedrun.Warps.Skid.PadMotion.Sites
