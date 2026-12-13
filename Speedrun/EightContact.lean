import Speedrun.TightBurst

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- The first eight advances need only be classified once the
camera and the movement prefix force their gains. For the fast
branch, each of the first four calls uses the fast falling rate.
The other three calls may use any gravity in the dry range. -/
structure EightContact (rom : ROM) (x : Nat → Int) (i : Nat)
    (y v : Nat → Int) (rate : Nat) : Prop where
  probe : ∀ k < 8, (0 < k → rate = 144) → RapidStep rom (x (i+k)) (x (i+k+1)) (y k) (v k)
  step : rate = 144 → ∀ k < 7, 0 ≤ v k → v k ≤ 1807 → 1280 ≤ y k%4096 →
    (k < 4 → Air.Step rom (y k) (v k) (y (k+1)) (v (k+1)) rate ∨
      Integrate rom (y k) (v k) (y (k+1)) (v (k+1)) rate) ∧
    (4 ≤ k → ∃ g, 96 ≤ g ∧ g ≤ 144 ∧ Integrate rom (y k) (v k) (y (k+1)) (v (k+1)) g)

/-- A descent through eight foot offsets cannot remain in the open
part of the row. The last three gravity calls can use any dry rate. -/
theorem eightOffsets {y v : Nat → Int}
    (foot : ∀ k < 8, 0 ≤ v k ∧ 1280 ≤ y k%4096)
    (initial : 0 ≤ v 0 → v 0 ≤ 1407)
    (move : ∀ k < 7, v k ≤ 1807 →
      y (k+1) = y k + v k ∧ FallUpdate (v k) (v (k+1)) ∧
      (k < 4 → min 1024 (v k + 144) ≤ v (k+1))) : False := by
  have down := (foot 0 (by decide)).1
  have small := initial down
  have stay := probeRow (n := 7) (y := y) (v := v) (by decide)
    (fun i h ↦ (foot i (by omega)).2) (fun i h ↦ (foot i (by omega)).1)
    (by omega) (by omega) (fun i h cap ↦ (move i h cap).imp_right And.left)
  have low := stay 0 (by decide)
  have high := stay 7 (by decide)
  have first (k : Nat) (h : k < 4) :
      y (k+1) = y k + v k ∧ min 1024 (v k + 144) ≤ v (k+1) := by
    obtain ⟨pos,_,speed⟩ := move k (by omega) (by have := stay k (by omega); omega)
    exact ⟨pos,speed h⟩
  have a := first 0 (by decide)
  have b := first 1 (by decide)
  have c := first 2 (by decide)
  have d := first 3 (by decide)
  simp only [Nat.reduceAdd] at a b c d
  have distance : y 4 + fallTravel 3 576 ≤ y 7 := by
    apply fallTravel.bound (u := v) (by decide) (by decide) (by omega)
    intro t l h
    obtain ⟨pos,step,_⟩ := move t h (by have := stay t (by omega); omega)
    unfold FallUpdate at step
    omega
  rw [show fallTravel 3 576 = 2016 by decide] at distance
  omega

theorem EightContact.blocked (code : WorldStore.ContactCode rom) (air : Air.Code rom)
    (strip : StripCode rom) (offset : OffsetCode rom)
    (path : EightContact rom x i y v 144)
    (rapid : ∀ k < 8, 33 ≤ x (i+k+1)-x (i+k) ∧
      463*256 ≤ x (i+k+1) ∧ x (i+k+1) < 479*256)
    (initial : 0 ≤ v 0 → v 0 ≤ 1407) : False := by
  have foot (k : Nat) (h : k < 8) := by
    obtain ⟨gain,left,right⟩ := rapid k h
    exact (path.probe k h (fun _ ↦ rfl)).foot code.pair.movement code.pair.wall code.loop
      code.column strip code.gate offset gain left right
  have move (k : Nat) (h : k < 7) (cap : v k ≤ 1807) :
      y (k+1) = y k + v k ∧ FallUpdate (v k) (v (k+1)) ∧
      (k < 4 → min 1024 (v k + 144) ≤ v (k+1)) := by
    obtain ⟨height,down,band⟩ := foot k (by omega)
    obtain ⟨first,later⟩ := path.step rfl k h down cap band
    by_cases early : k < 4
    · have call := (first early).elim (fun path ↦ path.integrate air code.pair.movement down) id
      obtain ⟨pos,speed⟩ := call.descendAtFoot code.gravity height down (by omega)
      exact ⟨pos,by unfold FallUpdate; omega,by omega⟩
    obtain ⟨g,lo,hi,call⟩ := later (by omega)
    obtain ⟨pos,speed⟩ := call.descendAtFoot code.gravity height down (by omega)
    exact ⟨pos,by unfold FallUpdate; omega,by omega⟩
  exact eightOffsets (y := y) (v := v) (fun k h ↦ (foot k h).2) initial move

/-- Eight moves must gain 1841 subpixels for the camera, leaving
only 207 to spare. Longer drifts can use the same argument when
their total loss is at most 223. -/
theorem eightGains (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (motion : FreezeSearch.MotionPrefix x a b) (time : b = a+9 ∨ slip x a b ≤ 223)
    (left : 463*256 ≤ x (a+1)) (right : x (a+1) < 471*256) :
    ∀ k < 8, 33 ≤ x (a+1+k+1)-x (a+1+k) ∧
      463*256 ≤ x (a+1+k+1) ∧ x (a+1+k+1) < 479*256 := by
  obtain ⟨_,_,duration,_,_,_,lead,_,v,f,trace,_⟩ := candidate.1
  obtain ⟨advance,_⟩ := pairedRecovery trace
  have gain : 1841 ≤ x b - x (a+1) := by omega
  have short := (shortlist candidate opening).1
  obtain ⟨w,g,slow,steps⟩ := motion
  rw [show min b (a+17) = b by omega] at steps
  unfold slip at time
  have tight := steps.tight slow (by omega) (by omega) (by omega)
  have rapid (k : Nat) (h : k < 8) := (tight (a+1+k) (by omega) (by omega)).2
  have pos (k : Nat) (h : k ≤ 8) :
      x (a+1) ≤ x (a+1+k) ∧ x (a+1+k) ≤ x (a+1)+256*(k:Int) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have := rapid k h
      rw [← Nat.add_assoc]
      omega
  intro k h
  have := pos (k+1) h
  rw [← Nat.add_assoc] at this
  exact ⟨(rapid k h).1,by omega,by omega⟩

/-- The selector and first gravity call agree on the initial rate.
After that, rising updates may use either dry rate. Only speed and
the selected rates are carried across the run-up. -/
def ProbeLaunch (rom : ROM) (x : Nat → Int) (a i : Nat) (speed : Int) (rate : Nat) :=
  ∃ (j : Nat) (cpu : CPU) (out : RAM) (v : Nat → Int),
    cpu.ram 0x704 = 0 ∧ cpu.ram 0x1d ≠ 3 ∧ Selector.launch cpu.ram = true ∧
    (∀ test : LaunchTest, run rom (.before 0xb51c) (Selector.vertical test)
      80 0xb450 cpu = Selector.vertical test out) ∧
    (j < a → launchClass (cpu.ram 0x700) ≠ .fast → ImpactRun rom x j a (cpu.ram 0x700)) ∧
    v 0 = verticalSpeed out ∧ v (i-j) = speed ∧ (out 0x70a).toNat = rate ∧
    LaunchSteps rom v (i-j) (out 0x709).toNat rate ∧
    (0 < i-j → ∃ p q, Integrate rom p (v 0) q (v 1) (out 0x709).toNat)

theorem ProbeLaunch.forced {speed : Int} (code : WorldStore.ContactCode rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (lo : a+1 ≤ i) (early : i+8 ≤ b) (down : 0 ≤ speed)
    (path : ProbeLaunch rom x a i speed rate) : rate = 144 ∧ speed ≤ 1295 := by
  obtain ⟨j,cpu,out,v,dry,free,pressed,entry,approach,initial,rfl,rfl,steps,first⟩ := path
  have history := steps.history cpu out dry free pressed entry initial
  have bounds (k : Nat) (h : k ≤ i-j) := (history k h).tight code.pair.jump code.gravity
  let c := launchClass (cpu.ram 0x700)
  let test : LaunchTest := fun _ high frac f g ↦ decide
    (256*NES.signedByte high.toFin + (frac.toNat : Int) = World11.Jump.launch c ∧
      (f.toNat:Int) = World11.Jump.gravity c 0 ∧ (g.toNat:Int) = World11.Jump.gravity c 1)
  have valid : initBytes test c = true := by unfold test; cases c <;> decide
  have sel := launch_model code.pair.jump cpu dry free pressed test
  rw [entry,valid] at sel
  obtain ⟨init,low,high⟩ := of_decide_eq_true sel
  have initEq : v 0 = World11.Jump.launch c := initial.trans init
  have le : World11.Jump.gravity c 0 ≤ World11.Jump.gravity c 1 := by cases c <;> decide
  have upper (k : Nat) (h : k < i-j) : v (k+1) ≤ v k + World11.Jump.gravity c k := by
    have lim := bounds k (by omega)
    obtain ⟨p,q,g,call,rate⟩ : ∃ p q g, Integrate rom p (v k) q (v (k+1)) g ∧
        (g:Int) ≤ World11.Jump.gravity c k := by
      cases k with
      | zero =>
        obtain ⟨p,q,call⟩ := first h
        exact ⟨p,q,_,call,Int.le_of_eq low⟩
      | succ k =>
        obtain ⟨p,q,g,call,choice,_⟩ := steps (k+1) h
        have same : World11.Jump.gravity c (k+1) = World11.Jump.gravity c 1 := by cases c <;> rfl
        exact ⟨p,q,g,call,by omega⟩
    obtain ⟨_,_,margin,height,step⟩ := call.rebaseLow code.gravity
    by_cases rising : v k < 0
    · have := (step.rise code.gravity margin lim.1 rising).2
      omega
    have := (step.descendAtFoot code.gravity (by omega) (by omega) (by omega)).2
    omega
  have fast : c = .fast := by
    apply Classical.byContradiction
    intro no
    apply ResetLaunch.excluded code.pair.movement start opening candidate candidate.1.2.1 lo early
    refine ⟨j,cpu.ram 0x700,v,?_,initEq,upper,down⟩
    exact (Nat.lt_or_ge j a).elim (fun h ↦ .inr ⟨approach h no,no⟩) Or.inl
  rw [fast,show World11.Jump.gravity .fast 1 = 144 by decide] at high
  have := bounds (i-j) (by omega)
  omega

def RapidEight (x : Nat → Int) (i : Nat) :=
  ∀ k < 8, 33 ≤ x (i+k+1)-x (i+k) ∧ 463*256 ≤ x (i+k+1) ∧ x (i+k+1) < 479*256

def EightRegion (x : Nat → Int) (a b i : Nat) :=
  RapidEight x i ∨ (i = a+1 ∧ (b = a+9 ∨ slip x a b ≤ 223) ∧
    463*256 ≤ x (a+1) ∧ x (a+1) < 471*256)

theorem EightRegion.rapid (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (motion : FreezeSearch.MotionPrefix x a b) (region : EightRegion x a b i) : RapidEight x i := by
  rcases region with done | ⟨rfl,time,left,right⟩
  · exact done
  intro k h
  obtain ⟨gain,range⟩ := eightGains candidate opening motion time left right k h
  exact ⟨by omega,range⟩

/-- Allow any eight-move interval after impact. If it fills the
whole drift, only the impact pixel is needed to identify the strip. -/
def EightCheck (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ i y v g, a+1 ≤ i ∧ i+8 ≤ b ∧ EightRegion x a b i ∧
    ProbeLaunch rom x a i (v 0) g ∧ EightContact rom x i y v g

theorem EightCheck.excluded (code : WorldStore.ContactCode rom) (air : Air.Code rom)
    (strip : StripCode rom) (offset : OffsetCode rom)
    (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x a b) (motion : FreezeSearch.MotionPrefix x a b)
    (path : EightCheck rom x a b) : False := by
  obtain ⟨i,y,v,g,lo,early,region,jump,contacts⟩ := path
  have rapid := region.rapid candidate opening motion
  obtain ⟨gain,left,right⟩ := rapid 0 (by decide)
  have down := ((contacts.probe 0 (by decide) (by omega)).foot code.pair.movement
    code.pair.wall code.loop code.column strip code.gate offset gain left right).2.1
  obtain ⟨rfl,small⟩ := jump.forced code start opening candidate lo early down
  exact contacts.blocked code air strip offset rapid (fun _ ↦ by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.EightCheck.excluded
#print axioms Speedrun.Warps.Skid.ProbeLaunch.forced
#print axioms Speedrun.Warps.Skid.eightGains
#print axioms Speedrun.Warps.Skid.EightContact.blocked
