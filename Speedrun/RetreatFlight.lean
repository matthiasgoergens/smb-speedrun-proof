import Speedrun.DropCache

namespace Speedrun.Warps.Skid
open Selector NES

/-- Only velocity is linked between calls. Rising calls may use either
launch rate. A descending call uses the saved fall rate. -/
def LaunchSteps (rom : ROM) (v : Nat → Int) (k low high : Nat) :=
  ∀ t < k, ∃ y z f, Integrate rom y (v t) z (v (t+1)) f ∧ (f = low ∨ f = high) ∧
    (0 ≤ v t → f = high)

theorem LaunchSteps.age {low high : Nat} (gravity : PlayerGravity rom)
    (steps : LaunchSteps rom v k low high)
    (start : -1280 ≤ v 0 ∧ v 0 ≤ -1024)
    (rates : 30 ≤ low ∧ low ≤ 144 ∧ 30 ≤ high ∧ high ≤ 144)
    (apex : 0 ≤ v k ∧ v k ≤ 15) : 8 ≤ k ∧ k ≤ 43 := by
  have speed (i : Nat) (le : i ≤ k) :
      min 1024 (-1280 + 30*(i : Int)) ≤ v i ∧ v i ≤ -1024 + 144*(i : Int) ∧
      (v i ≤ 1151 ∨ 128 < high ∧ 1280 ≤ v i ∧ v i ≤ 1295) := by
    induction i with
    | zero => simp; omega
    | succ t ih =>
      obtain ⟨y,z,f,call,rate,fixed⟩ := steps t le
      obtain ⟨p,q,margin,top,step⟩ := call.rebaseLow gravity
      obtain ⟨lower,upper,bound⟩ := ih (by omega)
      have force : 30 ≤ f ∧ f ≤ 144 := by omega
      by_cases up : v t < 0
      · have := (step.rise gravity margin (by omega) up).2
        omega
      have eq := fixed (by omega)
      have change := (step.descendAtFoot gravity (by omega) (by omega) (by omega)).2
      omega
  have := speed k (by omega)
  omega

/-- Move j begins the jump. Probe 203 observes its velocity after
204-j calls. The only long-range links are the velocity chain and
the two selector rates. No launch height or starting cache is given. -/
def LinkedJump (rom : ROM) (x : Nat → Int) (s : Nat → World11.Accel.Frame)
    (y u : Nat → Int) :=
  ∃ (j : Nat) (cpu : CPU) (out : RAM) (v : Nat → Int),
    cpu.ram 0x704 = 0 ∧ cpu.ram 0x1d ≠ 3 ∧ Selector.launch cpu.ram = true ∧
    (∀ test : LaunchTest, run rom (.before 0xb51c) (Selector.vertical test)
      80 0xb450 cpu = Selector.vertical test out) ∧
    v 0 = verticalSpeed out ∧ v (204-j) = u 203 ∧
    LaunchSteps rom v (204-j) (out 0x709).toNat (out 0x70a).toNat ∧
    (161 ≤ j → j ≤ 196 → DropCache rom x s j (cpu.ram 0x700)) ∧
    Air.Step rom (y 203) (u 203) (y 204) (u 204) (out 0x70a).toNat

theorem LinkedJump.launch (code : PairCode rom) (gravity : PlayerGravity rom)
    (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (apex : 0 ≤ u 203 ∧ u 203 ≤ 15) (jump : LinkedJump rom x s y u) :
    RetreatLaunch rom x y u := by
  obtain ⟨j,cpu,out,v,dry,free,pressed,entry,initial,final,steps,cache,call⟩ := jump
  let test : LaunchTest := fun _ h f a b ↦
    let w := 256*signedByte h.toFin + (f.toNat : Int)
    decide (-1280 ≤ w ∧ w ≤ -1024 ∧ 30 ≤ a.toNat ∧ a.toNat ≤ 144 ∧
      30 ≤ b.toNat ∧ b.toNat ≤ 144)
  have got := launch_model code.jump cpu dry free pressed test
  have valid : initBytes test (launchClass (cpu.ram 0x700)) = true := by
    cases launchClass (cpu.ram 0x700) <;> decide
  rw [entry,valid] at got
  obtain ⟨lo,hi,rates⟩ := of_decide_eq_true got
  have bounds : -1280 ≤ v 0 ∧ v 0 ≤ -1024 := by rw [initial]; exact ⟨lo,hi⟩
  have age := steps.age gravity bounds rates (by rwa [final])
  have high := (cache (by omega) (by omega)).high code.movement start opening candidate edge
    (by omega)
  refine ⟨cpu,out 0x70a,?_,dry,free,pressed,?_,call⟩
  · -- The opening and all subsequent linked calls already prove the
    -- cache at j, so no further calls are needed after that boundary.
    exact ⟨j,j,fun _ ↦ cpu.ram 0x700,fun _ ↦ false,fun _ ↦ 0,by omega,by omega,
      by omega,rfl,fun _ _ _ ↦ False.elim (by omega),.inl high⟩
  · have recorded := entry (fun _ _ _ _ g ↦ g == out 0x70a)
    exact recorded.trans (beq_self_eq_true _)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.LinkedJump.launch
#print axioms Speedrun.Warps.Skid.LaunchSteps.age

namespace Speedrun.Warps.WorldStore
open Skid

/-- No height restrictions on take-off. The movement calls alone
supply the speed byte, including if the player coasts before jumping. -/
def LinkedRetreat (rom : Selector.ROM) (x : Nat → Int) (s : Nat → World11.Accel.Frame)
    (a b n : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧ 477*256 ≤ x b ∧
  PipeScroll.FullTail rom x a b n ∧
  ∃ v f d y u row, v (a+1) ≤ (255 : Int) ∧ BurstSteps x v f (a+1) b ∧
    a+1 ≤ d ∧ d < b ∧ SideRetreat rom x v d ∧ RetreatBand x v y u (a+1) b row ∧
    (a = 200 → b = 212 → n = 576 → d = 202 → 120000 ≤ x 201 →
      (∀ t, 203 ≤ t → t ≤ 211 → LargeReset x v t) → LinkedJump rom x s y u)

theorem LinkedRetreat.excluded (code : ContactCode rom) (air : Air.Code rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (route : LinkedRetreat rom x s a b n) : False := by
  apply FallingRetreat.excluded code air room short candidate opening budget camera
  obtain ⟨left,right,far,tail,v,f,d,y,u,row,start,steps,lo,hi,side,band,path⟩ := route
  refine ⟨left,right,far,tail,v,f,d,y,u,row,start,steps,lo,hi,side,band,?_⟩
  intro ha hb hn hd edge resets
  subst a b
  obtain ⟨_,down,slow,_⟩ := band.tight (p := 203) (q := 211) (by decide) (by decide)
    (by decide) (resets 203 (by decide) (by decide)) (resets 211 (by decide) (by decide))
  exact (path rfl rfl hn hd edge resets).launch code.pair code.gravity room.start
    opening candidate edge ⟨down,slow⟩

theorem globalLinkedRetreat (ok : Sound step) (code : ContactCode rom) (air : Air.Code rom)
    (feet : ClearFeet rom) (run : SearchRun step ws es axe) (fast : axe < 17865) :
    ws = target ∧ 17844 ≤ axe ∧ ∃ (d : Direct axe), ∃ x s a b n,
      FastClocks d ∧ FourTwo.Search d.runFour 1 x ∧ FreezeSearch.Room x n 1 ∧
      n+475 ≤ d.runFour ∧ d.runFour ≤ 1051 ∧ FourTwo.Contender x a b ∧
      PipeBudget x a b n ∧ Outstanding rom x a b n ∧ Drop.Opening x s ∧
      ¬ FallingRetreat rom x a b n ∧ ¬ LinkedRetreat rom x s a b n := by
  obtain ⟨route,_,low,d,x,s,a,b,n,_,_,_,clock,_,hi,search,opening,_,_,time,room,
    camera,candidate,budget,_,_,_,_,gap⟩ :=
    globalContact ok run fast code.pair code.side code.floor code.brick code.clear feet
      code.gate code.loop code.column code.gravity code.coin
  exact ⟨route,low,d,x,s,a,b,n,clock,search,room,time,hi,candidate,budget,gap,opening,
    fun path ↦ path.excluded code air room (by omega) candidate opening budget camera,
    fun path ↦ path.excluded code air room (by omega) candidate opening budget camera⟩

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.globalLinkedRetreat
