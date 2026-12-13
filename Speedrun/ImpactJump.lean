import Speedrun.TurnBack
import Speedrun.DriftLanding
import Speedrun.LaunchBlock

namespace Speedrun.Warps.Skid
open Selector Offsets World11.Jump

theorem Call.walkAir (code : MotionCode rom)
    (call : Call rom i x y v w face next true) (low : v < 6400) :
    w ≤ 6399 ∧ w ≤ max 711 (v+416) := by
  have step := (call.bounds code).1
  by_cases pos : 256 ≤ v
  · refine ⟨(call.walkCap code pos).2 low (.inr rfl),?_⟩
    by_cases right : face = 1
    · have := step.right pos low right
      omega
    have := step.turn pos low (by rwa [← call.airFacing code rfl])
    omega
  have := step.gain
  omega

/-- Update j ends with the speed used to select the jump on j+1.
The final call ends at the raw position before a one-pixel correction. -/
structure ImpactRun (rom : ROM) (x : Nat → Int) (j a : Nat) (speed : Byte) : Prop where
  start : 50 ≤ j
  time : j < a
  trace : ∃ (raw v : Nat → Int), raw j = x j ∧ raw (a+1) = x (a+1)+256 ∧
    v 1 / 256 ≤ (speed.toNat : Int) ∧
    ∀ i ≤ a-j, ∃ face next air, (0 < i → air = true) ∧
      Call rom (i+1) (raw (j+i)) (raw (j+i+1)) (v i) (v (i+1)) face next air

def ImpactRun.limit (base : Int) (i : Nat) := min 6399 (base+416*(i : Int))

theorem ImpactRun.price {speed : Byte} (code : MotionCode rom) (run : ImpactRun rom x j a speed)
    (lo : 4095 ≤ base) (hi : base ≤ 6399) (slow : (speed.toNat : Int)*256+255 ≤ base) :
    lost x j + deficit (ImpactRun.limit base) (a-j+1) + 256 ≤ lost x (a+1) := by
  obtain ⟨raw,v,start,finish,initial,calls⟩ := run.trace
  have steps (i : Nat) (h : i ≤ a-j) :
      v (i+1) ≤ ImpactRun.limit base i ∧ raw (j+i+1) - raw (j+i) ≤ max 0 (16*(v (i+1)/256)) := by
    induction i with
    | zero =>
      obtain ⟨_,_,_,_,call⟩ := calls 0 h
      unfold ImpactRun.limit
      simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero,Nat.reduceAdd]
      exact ⟨by omega,(call.bounds code).2.1⟩
    | succ i ih =>
      have old := (ih (by omega)).1
      obtain ⟨_,_,_,fly,call⟩ := calls (i+1) h
      rw [fly (by omega)] at call
      unfold ImpactRun.limit at *
      have := call.walkAir code (by omega)
      exact ⟨by omega,(call.bounds code).2.1⟩
  have win : Window raw j (a-j+1) (ImpactRun.limit base) := by
    intro i h
    have := steps i (by omega)
    unfold ImpactRun.limit at *
    omega
  have loss := charge win
  rw [show j+(a-j+1)=a+1 by have := run.time; omega] at loss
  unfold lost at *
  omega

private theorem shortfall {k d : Nat} {base : Int}
    (row : base = 4095 ∧ d = 10 ∨ base = 6399 ∧ d = 12)
    (positive : 1 ≤ k) :
    2992 ≤ deficit (ImpactRun.limit base) k + 384*max 0 ((d : Int)-k) := by
  by_cases small : k ≤ 12
  · have table : ∀ n : Fin 13, 1 ≤ n.val →
        2992 ≤ deficit (ImpactRun.limit base) n.val + 384*max 0 ((d : Int)-n.val) := by
      rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
    exact table ⟨k,by omega⟩ positive
  have bound : 2992 ≤ deficit (ImpactRun.limit base) k := by
    have large : 12 ≤ k := by omega
    clear small positive
    induction large with
    | refl => rcases row with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel
    | step => rw [deficit]; omega
  omega

private theorem ImpactRun.young {i : Nat} {speed : Byte} (code : MotionCode rom)
    (run : ImpactRun rom x j a speed)
    (lo : a+1 ≤ i) (deadline : lost x (a+1) - lost x j + 384*((i : Int)-a-1) ≤ 3232) :
    (speed.toNat < 16 → i-j < 10) ∧ (speed.toNat < 25 → i-j < 12) := by
  have order := run.time
  have age (base : Int) (d : Nat) (row : base = 4095 ∧ d = 10 ∨ base = 6399 ∧ d = 12)
      (low : (speed.toNat : Int)*256+255 ≤ base) : i-j < d := by
    have := run.price code (base := base) (by omega) (by omega) low
    have := shortfall (k := a-j+1) row (by omega)
    omega
  exact ⟨fun _ ↦ age 4095 10 (.inl ⟨rfl,rfl⟩) (by omega),
    fun _ ↦ age 6399 12 (.inr ⟨rfl,rfl⟩) (by omega)⟩

/-- At least eight gains are needed. Even allowing arbitrary reversals,
the first of two gains separated by at least seven updates is too early for a
slow or medium launch to have reached its apex. -/
theorem ImpactRun.early {speed : Byte} (code : MotionCode rom)
    (run : ImpactRun rom x j a speed) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256) :
    ∃ i, a+1 ≤ i ∧ i+8 ≤ b ∧ x i ≤ x (a+1) ∧ x i < x (i+1) ∧
      (speed.toNat < 16 → i-j < 10) ∧ (speed.toNat < 25 → i-j < 12) := by
  obtain ⟨target,upper,_,room⟩ := candidate
  obtain ⟨_,drift,time,_,gain,_,_,_,v,f,trace,_⟩ := target
  obtain ⟨i,t,lo,sep,last,pos,adv,_⟩ := separated (k := 7) cap (by omega) (by omega)
  have recovery := (pairedRecovery trace).2
  have order := run.time
  have pre := mono room run.start (by omega)
  have first := opening.cost
  have deadline : lost x (a+1) - lost x j + 384*((i : Int)-a-1) ≤ 3232 := by
    unfold lost at *
    omega
  exact ⟨i,lo,by omega,pos,adv,run.young code lo deadline⟩

/-- Only the upper gravity envelope up to the necessary gain is
needed. Allow any vertical origin and any hold pattern. -/
def DescentGain (x : Nat → Int) (j a b : Nat) (c : Class) :=
  ∀ i, a+1 ≤ i → i+8 ≤ b → x i ≤ x (a+1) → x i < x (i+1) →
    ∃ v : Nat → Int, v 0 = World11.Jump.launch c ∧
      (∀ k < i-j, v (k+1) ≤ v k + gravity c k) ∧ 0 ≤ v (i-j)

private theorem apexEnvelope (c : Class) (v : Nat → Int) (age : Nat)
    (init : v 0 = World11.Jump.launch c)
    (steps : ∀ k < age, v (k+1) ≤ v k + gravity c k)
    (fall : 0 ≤ v age) : 0 ≤ (World11.Jump.envelope c age).2 := by
  have bound (k : Nat) (le : k ≤ age) : v k ≤ (World11.Jump.envelope c k).2 := by
    induction k with
    | zero => simp [World11.Jump.envelope,init]
    | succ k ih =>
      have := ih (by omega)
      have := steps k le
      simp only [World11.Jump.envelope]
      omega
  exact Int.le_trans fall (bound age (by omega))

private theorem fastOfApex (speed : Byte) (v : Nat → Int) (age : Nat)
    (slow : speed.toNat < 16 → age < 10) (medium : speed.toNat < 25 → age < 12)
    (init : v 0 = World11.Jump.launch (launchClass speed))
    (steps : ∀ k < age, v (k+1) ≤ v k + gravity (launchClass speed) k)
    (fall : 0 ≤ v age) : launchClass speed = .fast := by
  have apex := apexEnvelope _ v age init steps fall
  unfold launchClass at *
  split at apex
  · have neg : ∀ t : Fin 10, (World11.Jump.envelope .slow t.val).2 < 0 := by decide +kernel
    exact (Int.not_lt.mpr apex (neg ⟨age,slow (by assumption)⟩)).elim
  split at apex
  · have neg : ∀ t : Fin 12, (World11.Jump.envelope .medium t.val).2 < 0 := by decide +kernel
    exact (Int.not_lt.mpr apex (neg ⟨age,medium (by assumption)⟩)).elim
  rename_i low mid
  simp only [low,mid,↓reduceIte]

/-- The first of eight separated resets is descending. Allow a new
jump after impact, or charge the approach via a linked impact run.
No height, subsequent gravity or individual drift cap is needed. -/
def ResetLaunch (rom : ROM) (x : Nat → Int) (a i : Nat)
    (probe : Int → Prop := fun w ↦ 0 ≤ w) :=
  ∃ (j : Nat) (speed : Byte) (v : Nat → Int),
    (a ≤ j ∨ (ImpactRun rom x j a speed ∧ launchClass speed ≠ .fast)) ∧
    v 0 = World11.Jump.launch (launchClass speed) ∧
    (∀ k < i-j, v (k+1) ≤ v k + gravity (launchClass speed) k) ∧ probe (v (i-j))

theorem ResetLaunch.excluded (code : MotionCode rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (avg : x b - x (a+1) ≤ 256*((b : Int)-a-1)) (lo : a+1 ≤ i)
    (early : i+8 ≤ b) (path : ResetLaunch rom x a i) : False := by
  obtain ⟨j,speed,v,origin,init,steps,down⟩ := path
  rcases origin with late | ⟨run,notFast⟩
  · have time := (shortlist candidate opening).1
    have neg : ∀ c : Class, ∀ t : Fin 9, (World11.Jump.envelope c t.val).2 < 0 := by
      intro c
      cases c <;> decide +kernel
    exact (Int.not_lt.mpr (apexEnvelope _ v (i-j) init steps down))
      (neg _ ⟨i-j,by omega⟩)
  obtain ⟨target,upper,_,room⟩ := candidate
  obtain ⟨_,_,_,_,_,_,_,_,u,f,trace,_⟩ := target
  have recovery := (pairedRecovery trace).2
  have order := run.time
  have pre := mono room run.start (by omega)
  have first := opening.cost
  have deadline : lost x (a+1) - lost x j + 384*((i : Int)-a-1) ≤ 3232 := by
    unfold lost at *
    omega
  obtain ⟨slow,medium⟩ := run.young code lo deadline
  exact notFast (fastOfApex speed v (i-j) slow medium init steps down)

theorem ImpactRun.fast {speed : Byte} (code : MotionCode rom)
    (run : ImpactRun rom x j a speed) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (down : DescentGain x j a b (launchClass speed)) :
    launchClass speed = .fast := by
  obtain ⟨i,lo,hi,pos,adv,slow,medium⟩ := run.early code start opening candidate cap
  obtain ⟨v,init,steps,fall⟩ := down i lo hi pos adv
  exact fastOfApex speed v (i-j) slow medium init steps fall

/-- Fast jumps use the foot-band proof. For other launch speeds the
horizontal and vertical prefixes alone suffice, at any wall. -/
def JumpCoverage (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  (∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256) ∧
  ((∃ j speed, ImpactRun rom x j a speed ∧
    DescentGain x j a b (launchClass speed) ∧ launchClass speed ≠ .fast) ∨
   (465*256 ≤ x (a+1) ∧ x (a+1) < 476*256 ∧
    ∃ hold delay offset, 1 ≤ hold ∧ hold ≤ 32 ∧ FootFlight rom x a b hold delay offset))

theorem JumpCoverage.excluded (code : MotionCode rom) (floor : BandCode rom)
    (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x a b) (cover : JumpCoverage rom x a b) : False := by
  obtain ⟨cap,⟨_,_,run,down,low⟩ | ⟨left,right,_,_,_,lo,hi,flight⟩⟩ := cover
  · exact low (run.fast code start opening candidate cap down)
  have := (earlyGain floor candidate.1 cap right lo hi flight).1
  omega

/-- Through the last guaranteed rising update, use the actual
selector bytes with only an upper bound on gravity increments. -/
theorem launchRising {age : Nat} (tree : JumpTree rom)
    (cpu : CPU) (out : RAM) (dry : cpu.ram 0x704 = 0) (free : cpu.ram 0x1d ≠ 3)
    (pressed : Selector.launch cpu.ram = true)
    (entry : ∀ post, Selector.run rom (.before 0xb51c) post 80 0xb450 cpu = post out)
    (low : (cpu.ram 0x700).toNat < 25)
    (v : Nat → Int)
    (init : v 0 = 256 * NES.signedByte (out 0x9f).toFin + (out 0x433).toNat)
    (steps : ∀ k < age, v (k+1) ≤ v k +
      (if k = 0 then out 0x709 else out 0x70a).toNat)
    (slow : (cpu.ram 0x700).toNat < 16 → age < 10)
    (medium : (cpu.ram 0x700).toNat < 25 → age < 12) : v age < 0 := by
  apply Int.lt_of_not_ge
  intro fall
  let c := launchClass (cpu.ram 0x700)
  let test : LaunchTest := fun _ high frac first later =>
    decide (256 * NES.signedByte high.toFin + (frac.toNat : Int) = World11.Jump.launch c ∧
      (first.toNat : Int) = gravity c 0 ∧ (later.toNat : Int) = gravity c 1)
  have ok : initBytes test c = true := by unfold test; cases c <;> decide
  have got := launch_model tree cpu dry free pressed test
  rw [entry,ok] at got
  obtain ⟨speedEq,first,later⟩ := of_decide_eq_true got
  have fast : c = .fast := by
    apply fastOfApex _ v age slow medium (init.trans speedEq) _ fall
    intro k h
    have step := steps k (by omega)
    cases k with
    | zero => simpa only [↓reduceIte,first] using step
    | succ k =>
      simp only [Nat.succ_ne_zero,↓reduceIte,later] at step
      exact step
  have lt : cpu.ram 0x700 < 25 := low
  simp only [c,launchClass,lt,↓reduceIte] at fast
  split at fast <;> contradiction

/-- Use the same cached speed for the horizontal bound and the CPU
jump selector. Only link vertical motion through update eleven.
A slower launch must gain X while still rising. -/
theorem ImpactRun.rising (code : MotionCode rom) (tree : JumpTree rom)
    (cpu : CPU) (out : RAM) (dry : cpu.ram 0x704 = 0) (free : cpu.ram 0x1d ≠ 3)
    (pressed : Selector.launch cpu.ram = true)
    (entry : ∀ post, Selector.run rom (.before 0xb51c) post 80 0xb450 cpu = post out)
    (low : (cpu.ram 0x700).toNat < 25)
    (run : ImpactRun rom x j a (cpu.ram 0x700)) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (v : Nat → Int)
    (init : v 0 = 256 * NES.signedByte (out 0x9f).toFin + (out 0x433).toNat)
    (steps : ∀ k < min 11 (b-j), v (k+1) ≤ v k +
      (if k = 0 then out 0x709 else out 0x70a).toNat) :
    ∃ i, a+1 ≤ i ∧ i+8 ≤ b ∧ x i ≤ x (a+1) ∧ x i < x (i+1) ∧
      i-j < 12 ∧ v (i-j) < 0 := by
  obtain ⟨i,lo,hi,pos,adv,slow,medium⟩ := run.early code start opening candidate cap
  have age := medium low
  exact ⟨i,lo,hi,pos,adv,age,launchRising tree cpu out dry free pressed entry low v init
    (fun k h ↦ steps k (by omega)) slow medium⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ImpactRun.early
#print axioms Speedrun.Warps.Skid.ImpactRun.fast
#print axioms Speedrun.Warps.Skid.ImpactRun.rising
#print axioms Speedrun.Warps.Skid.JumpCoverage.excluded
#print axioms Speedrun.Warps.Skid.ResetLaunch.excluded
