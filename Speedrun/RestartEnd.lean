import Speedrun.SpanFlight
import Speedrun.Restart
import Speedrun.NextDrift

namespace Speedrun.Warps.WorldStore
open Skid Selector

/-- A new jump after a landing. Link speed across the calls but
allow arbitrary heights, button histories and either rate on every
update. The selector only has to supply the two rate bytes and speed. -/
def FreshJump (rom : ROM) (age : Nat) (speed : Int) :=
  ∃ (k : Nat) (cpu : CPU) (out : RAM) (v : Nat → Int),
    1 ≤ k ∧ k ≤ age ∧ cpu.ram 0x704 = 0 ∧ cpu.ram 0x1d ≠ 3 ∧
    Selector.launch cpu.ram = true ∧
    (∀ test : LaunchTest, run rom (.before 0xb51c) (Selector.vertical test)
      80 0xb450 cpu = Selector.vertical test out) ∧
    v 0 = verticalSpeed out ∧ v k = speed ∧
    (∀ t < k, ∃ y z f, Integrate rom y (v t) z (v (t+1)) f ∧
      (f = (out 0x709).toNat ∨ f = (out 0x70a).toNat))

theorem FreshJump.rising {speed : Int} (code : DriftCode rom) (young : age ≤ 8)
    (path : FreshJump rom age speed) : speed < 0 := by
  obtain ⟨k,cpu,out,v,_,limit,dry,free,pressed,entry,initial,rfl,steps⟩ := path
  let test : LaunchTest := fun _ h f a b ↦
    let w := 256*NES.signedByte h.toFin + (f.toNat : Int)
    decide ((w = -1024 ∧ a.toNat ≤ 112 ∧ b.toNat ≤ 112) ∨
      (w = -1280 ∧ a.toNat ≤ 144 ∧ b.toNat ≤ 144))
  have sel := launch_model code.pair.jump cpu dry free pressed test
  have valid : initBytes test (launchClass (cpu.ram 0x700)) = true := by
    cases launchClass (cpu.ram 0x700) <;> decide
  rw [entry,valid] at sel
  have profile : (v 0 = -1024 ∧ (out 0x709).toNat ≤ 112 ∧ (out 0x70a).toNat ≤ 112) ∨
      (v 0 = -1280 ∧ (out 0x709).toNat ≤ 144 ∧ (out 0x70a).toNat ≤ 144) := by
    rw [initial]
    exact of_decide_eq_true sel
  have bound (t : Nat) (h : t ≤ k) : -1280 ≤ v t ∧ v t < 0 ∧
      (v 0 = -1024 → v t ≤ -1024+112*(t:Int)) ∧ v t ≤ v 0+144*(t:Int) := by
    induction t with
    | zero => omega
    | succ t ih =>
      obtain ⟨lo,up,slow,fast⟩ := ih (by omega)
      obtain ⟨y,z,f,call,rate⟩ := steps t h
      obtain ⟨_,_,margin,_,step⟩ := call.rebaseLow code.gravity
      have := (step.rise code.gravity margin lo up).2
      omega
  exact (bound k (by omega)).2.1

/-- The second advance either ends at release or is too large for
an ordinary move retaining positive speed, even after a run-up. -/
def RestartGate (x : Nat → Int) (a b i j : Nat) :=
  GateSpan x a b i j ∧ j ≤ i+9 ∧ x (j+1) < 479*256 ∧
    slip x a b < 528 ∧ b-(a+1) ≤ 15 ∧
    ((33 ≤ x (j+1)-x j ∧ (65 ≤ x (j+1)-x j ∨ 33 ≤ x j-x (j-1))) ∨ j+1 = b)

/-- Link the ordinary movement output to its own drift speed
trace or, at release, the first velocity in the recovery. -/
def EndLink (x : Nat → Int) (a b j : Nat) (v : Int) :=
  if j+1 = b then ∃ r g, r 0 = v ∧ Recovery.Trace x b 21 r g
  else ∃ vel f, vel (j+1) = v ∧ vel (a+1) ≤ (255 : Int) ∧ BurstSteps x vel f (a+1) b

theorem EndLink.slow (gate : RestartGate x a b i j) (link : EndLink x a b j v) :
    v ≤ 255 := by
  obtain ⟨⟨lo,gap,hi,_⟩,_,_,loss,time,condition⟩ := gate
  unfold EndLink at link
  split at link
  · obtain ⟨r,g,rfl,trace⟩ := link
    exact trace.start
  obtain ⟨vel,f,out,slow,steps⟩ := link
  have := (steps.looseMoves slow (by omega) time (by unfold slip at loss; omega)
    j (by omega) hi).2
  omega

/-- Test only the last selected advance. A small ordinary move at
release must pass its resulting speed to the recovery trace. -/
def RestartEnd (rom : ROM) (x : Nat → Int) (a b j age : Nat) :=
  (∃ i u v face next air, Call rom i (x j) (x (j+1)) u v face next air ∧
    ((33 ≤ x (j+1)-x j ∧ u ≤ 255) ∨
     EndLink x a b j v)) ∨
  ForwardSide rom (x (j+1)) ∨
  (∃ w, FootPass rom w ∧ (FreshJump rom age w ∨
    ∃ y, OffsetPass rom y ∧ RestartProbe rom age y w))

theorem RestartEnd.excludedOfSlow (code : DriftCode rom) (span : GateSpan x a b i j)
    (time : j ≤ i+9) (right : x (j+1) < 479*256)
    (bound : ∀ v, EndLink x a b j v → v ≤ 255)
    (path : RestartEnd rom x a b j (j-i-1)) : False := by
  obtain ⟨_,gap,_,_,gain,_,_,inside⟩ := span
  have left := (inside j (by omega) (by omega)).1
  have young : j-i-1 ≤ 8 := by omega
  rcases path with ⟨i,u,v,face,next,air,call,link⟩ | side | ⟨w,foot,probe⟩
  · obtain ⟨step,move,_⟩ := call.bounds code.pair.movement
    rcases link with ⟨fast,slow⟩ | linked
    · have := step.gain
      omega
    have := bound v linked
    omega
  · exact side.excluded code (by omega) right
  have down := foot.down code.gate
  rcases probe with jump | ⟨y,offset,restart⟩
  · exact (Int.not_lt.mpr down) (jump.rising code young)
  have band := offset.band code.offset
  rcases restart with ⟨height,base,state,eq,land⟩ | ground | ⟨k,c,u,_,le,init,step,rfl⟩
  · have := (land.result code.pair.snap).1
    omega
  · have := ground.aligned code.pair.snap code.pair.wall
    omega
  have := risingEight c u init step (by omega)
  omega

theorem RestartEnd.excluded (code : DriftCode rom) (gate : RestartGate x a b i j)
    (path : RestartEnd rom x a b j (j-i-1)) : False :=
  path.excludedOfSlow code gate.1 gate.2.1 gate.2.2.1 (fun _ ↦ EndLink.slow gate)

def Restarted (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ i j, RestartGate x a b i j ∧ RestartEnd rom x a b j (j-i-1)

theorem Restarted.excluded (code : DriftCode rom) (path : Restarted rom x a b) : False := by
  obtain ⟨_,_,gate,last⟩ := path
  exact last.excluded code gate

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.FreshJump.rising
#print axioms Speedrun.Warps.WorldStore.RestartEnd.excluded
