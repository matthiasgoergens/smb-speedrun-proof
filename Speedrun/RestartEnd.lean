import Speedrun.SpanFlight
import Speedrun.Restart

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

/-- Test only the last selected advance. A small ordinary move at
release must pass its resulting speed to the recovery trace. -/
def RestartEnd (rom : ROM) (x : Nat → Int) (b j age : Nat) :=
  (∃ i u v face next air, Call rom i (x j) (x (j+1)) u v face next air ∧
    ((33 ≤ x (j+1)-x j ∧ u ≤ 255) ∨
     (j+1 = b ∧ ∃ vel f, vel 0 = v ∧ Recovery.Trace x b 21 vel f))) ∨
  ForwardSide rom (x (j+1)) ∨
  (∃ w, FootPass rom w ∧ (FreshJump rom age w ∨
    ∃ y, OffsetPass rom y ∧ RestartProbe rom age y w))

theorem RestartEnd.excluded (code : DriftCode rom) (young : age ≤ 8)
    (gain : 0 < x (j+1)-x j) (left : 469*256 ≤ x (j+1)) (right : x (j+1) < 479*256)
    (path : RestartEnd rom x b j age) : False := by
  rcases path with ⟨i,u,v,face,next,air,call,link⟩ | side | ⟨w,foot,probe⟩
  · obtain ⟨step,move,_⟩ := call.bounds code.pair.movement
    rcases link with ⟨fast,slow⟩ | ⟨_,vel,f,init,trace⟩
    · have := step.gain
      omega
    have := trace.start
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

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.FreshJump.rising
#print axioms Speedrun.Warps.WorldStore.RestartEnd.excluded
