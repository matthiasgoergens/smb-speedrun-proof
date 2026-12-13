import Speedrun.RetreatFlight
import Speedrun.RapidWindow

namespace Speedrun.Warps.Skid
open Selector NES

theorem LaunchSteps.history {v : Nat → Int} (cpu : CPU) (out : RAM)
    (dry : cpu.ram 0x704 = 0) (free : cpu.ram 0x1d ≠ 3)
    (pressed : Selector.launch cpu.ram = true)
    (entry : ∀ test : LaunchTest, run rom (.before 0xb51c) (Selector.vertical test)
      80 0xb450 cpu = Selector.vertical test out)
    (initial : v 0 = verticalSpeed out)
    (steps : LaunchSteps rom v length (out 0x709).toNat (out 0x70a).toNat) :
    ∀ k ≤ length, DryHistory rom (v k) (out 0x70a).toNat := by
  have history (k : Nat) (h : k ≤ length) : DryHistory rom (v k) (out 0x70a).toNat := by
    induction k with
    | zero =>
      rw [initial]
      apply DryHistory.jump cpu dry free pressed
      let test : LaunchTest := fun _ b f _ g ↦ decide
        (256*signedByte b.toFin + (f.toNat : Int) = verticalSpeed out ∧
          g.toNat = (out 0x70a).toNat)
      exact (entry test).trans (decide_eq_true ⟨rfl,rfl⟩)
    | succ t ih =>
      obtain ⟨_,_,_,call,_,link⟩ := steps t h
      exact (ih (by omega)).update call link
  exact history

theorem LinkedJump.initial (tree : JumpTree rom) (gravity : PlayerGravity rom)
    (jump : LinkedJump rom x s y u) : u 203 ≤ 1295 := by
  obtain ⟨j,cpu,out,v,dry,free,pressed,entry,initial,final,steps,_⟩ := jump
  have history := steps.history cpu out dry free pressed entry initial
  have := (history _ (Nat.le_refl _)).tight tree gravity
  omega

/-- The probes can initially be in different rows. The saved rate
only needs to survive until the first falling call for nine probes.
For eight, the next three calls must retain at least that increment. -/
structure RapidDrift (stop : Nat) (rom : ROM) (x : Nat → Int) (s : Nat → World11.Accel.Frame)
    (y u : Nat → Int) : Prop where
  jump : LinkedJump rom x s y u
  probe : ∀ t, 203 ≤ t → t ≤ stop → RapidStep rom (x t) (x (t+1)) (y t) (u t)
  fall : ∀ t, 204 ≤ t → t < stop → 0 ≤ u t → u t ≤ 1807 → 1280 ≤ y t%4096 →
    ∃ g : Nat, 96 ≤ g ∧ g ≤ 144 ∧ (stop = 210 → t ≤ 206 → u 204 - u 203 ≤ g) ∧
      Integrate rom (y t) (u t) (y (t+1)) (u (t+1)) g

abbrev NineDrift := RapidDrift 211
abbrev EightDrift := RapidDrift 210

theorem RapidDrift.blocked (length : stop = 210 ∨ stop = 211)
    (code : WorldStore.ContactCode rom) (air : Air.Code rom) (strip : StripCode rom) (offset : OffsetCode rom)
    (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (path : RapidDrift stop rom x s y u)
    (rapid : ∀ t, 203 ≤ t → t ≤ stop → 33 ≤ x (t+1)-x t ∧
      463*256 ≤ x (t+1) ∧ x (t+1) < 479*256) : False := by
  have foot (t : Nat) (lo : 203 ≤ t) (hi : t ≤ stop) := by
    obtain ⟨gain,left,right⟩ := rapid t lo hi
    exact (path.probe t lo hi).foot code.pair.movement code.pair.wall code.loop
      code.column strip code.gate offset gain left right
  have move (t : Nat) (lo : 203 ≤ t) (hi : t < stop) (cap : u t ≤ 1807) :
      y (t+1) = y t + u t ∧ FallUpdate (u t) (u (t+1)) ∧
      (stop = 210 → t ≤ 206 → min 1024 (u t + (u 204 - u 203)) ≤ u (t+1)) := by
    obtain ⟨height,down,band⟩ := foot t lo (by omega)
    have link : ∃ g : Nat, 96 ≤ g ∧ g ≤ 144 ∧
        (t ≠ 203 → stop = 210 → t ≤ 206 → u 204 - u 203 ≤ g) ∧
        Integrate rom (y t) (u t) (y (t+1)) (u (t+1)) g := by
      by_cases first : t = 203
      · subst t
        obtain ⟨j,cpu,out,v,dry,free,pressed,entry,_,_,_,_,call⟩ := path.jump
        let test : LaunchTest := fun _ _ _ _ g ↦ decide (96 ≤ g.toNat ∧ g.toNat ≤ 144)
        have valid : initBytes test (launchClass (cpu.ram 0x700)) = true := by
          cases launchClass (cpu.ram 0x700) <;> decide
        rw [← launch_model code.pair.jump cpu dry free pressed test,entry] at valid
        exact ⟨_,(of_decide_eq_true valid).1,(of_decide_eq_true valid).2,
          fun h ↦ (h rfl).elim,call.integrate air code.pair.movement down⟩
      obtain ⟨g,l,h,same,call⟩ := path.fall t (by omega) hi down cap band
      exact ⟨g,l,h,fun _ ↦ same,call⟩
    obtain ⟨g,low,high,same,call⟩ := link
    obtain ⟨pos,speed⟩ := call.descendAtFoot code.gravity height down (by omega)
    refine ⟨pos,by unfold FallUpdate; omega,?_⟩
    intro short early
    by_cases first : t = 203
    · subst t
      simp only [Nat.reduceAdd]
      omega
    have := same first short early
    omega
  have initial := path.jump.initial code.pair.jump code.gravity
  have stay := probeRow (n := stop-203) (y := fun i ↦ y (203+i)) (v := fun i ↦ u (203+i))
    (by omega) (fun i h ↦ (foot (203+i) (by omega) (by omega)).2.2)
    (fun i h ↦ (foot (203+i) (by omega) (by omega)).2.1)
    (by simp; omega) (by simp; omega)
    (fun i h hcap ↦ (move (203+i) (by omega) (by omega) hcap).imp_right And.left)
  have first := stay 0 (by omega)
  have last := stay (stop-203) (by omega)
  rw [show 203+(stop-203) = stop by omega] at last
  simp only [Nat.reduceAdd] at first last
  have step (t : Nat) (lo : 203 ≤ t) (hi : t < stop) :
      y t + u t ≤ y (t+1) ∧ min 1024 (u t + 96) ≤ u (t+1) := by
    have bound := (stay (t-203) (by omega)).2.2
    rw [show 203+(t-203) = t by omega] at bound
    obtain ⟨pos,update,_⟩ := move t lo hi (by omega)
    unfold FallUpdate at update
    omega
  have down := (foot 203 (by omega) (by omega)).2.1
  have slow := (bandSpan 203 stop (by omega) (Int.le_refl 96) down (by omega)
    step).2.2.1
  have launch := path.jump.launch code.pair code.gravity start opening candidate edge ⟨down,by omega⟩
  have speed := launch.increment code.pair air code.gravity start opening candidate edge
    down (foot 204 (by decide) (by omega)).2.1
  have a := step 203 (by decide) (by omega)
  simp only [Nat.reduceAdd] at a
  rcases length with rfl | rfl
  · have next (t : Nat) (lo : 204 ≤ t) (hi : t ≤ 206) :
        y (t+1) = y t + u t ∧ min 1024 (u t + 144) ≤ u (t+1) := by
      have bound := (stay (t-203) (by omega)).2.2
      rw [show 203+(t-203) = t by omega] at bound
      obtain ⟨pos,_,fast⟩ := move t (by omega) (by omega) (by omega)
      have := fast rfl hi
      exact ⟨pos,by omega⟩
    have c := next 204 (by decide) (by decide)
    have d := next 205 (by decide) (by decide)
    have e := next 206 (by decide) (by decide)
    simp only [Nat.reduceAdd] at c d e
    have distance := fallTravel.bound (by decide : 207+3 ≤ 210) (by decide : (0:Int) ≤ 576)
      (by omega : 576 ≤ u 207) (fun t l h ↦ step t (by omega) h)
    rw [show fallTravel 3 576 = 2016 by decide] at distance
    omega
  have distance := fallTravel.bound (by decide : 204+7 ≤ 211) (by decide : (0:Int) ≤ 144)
    (by omega : 144 ≤ u 204) (fun t l h ↦ step t (by omega) h)
  rw [show fallTravel 7 144 = 3024 by decide] at distance
  omega

/-- Endpoints alone force all checks to be rapid. No reset labels
or constraints on the first two drift moves are needed. -/
theorem RapidDrift.deadline (length : stop = 210 ∨ stop = 211)
    (code : WorldStore.ContactCode rom) (air : Air.Code rom) (strip : StripCode rom) (offset : OffsetCode rom)
    (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (path : RapidDrift stop rom x s y u) (cap : DriftCapAt x 202 (stop+1))
    (before : x 203 ≤ 120031) : x (stop+1) < ((stop:Int)+266)*256 := by
  apply Int.lt_of_not_ge
  intro far
  have bound (i j : Nat) (lo : 203 ≤ i) (order : i ≤ j) (hi : j ≤ (stop+1)) :
      x j - x i ≤ 256*((j:Int)-i) := by
    induction order with
    | refl => omega
    | @step k le ih =>
      change i ≤ k at le
      have := ih (by omega)
      have := cap k (by omega) (by omega)
      rw [Nat.succ_eq_add_one]
      omega
  apply path.blocked length code air strip offset start opening candidate edge
  intro t l h
  have gain := slipAt cap (t := t) l (by omega)
  unfold slip at gain
  simp only [Nat.reduceAdd] at gain
  have := bound 203 (t+1) (by omega) (by omega) (by omega)
  have := bound (t+1) (stop+1) (by omega) (by omega) (by omega)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.RapidDrift.blocked

#print axioms Speedrun.Warps.Skid.RapidDrift.deadline

namespace Speedrun.Warps.WorldStore
open Skid

theorem globalRapidDrift (ok : Sound step) (code : ContactCode rom) (air : Air.Code rom)
    (strip : StripCode rom) (offset : OffsetCode rom)
    (feet : ClearFeet rom) (run : SearchRun step ws es axe) (fast : axe < 17865) :
    ws = target ∧ 17844 ≤ axe ∧ ∃ (d : Direct axe), ∃ x s a b n,
      FastClocks d ∧ FourTwo.Search d.runFour 1 x ∧ FreezeSearch.Room x n 1 ∧
      n+475 ≤ d.runFour ∧ d.runFour ≤ 1051 ∧ FourTwo.Contender x a b ∧
      PipeBudget x a b n ∧ Outstanding rom x a b n ∧ Drop.Opening x s ∧
      ¬ FallingRetreat rom x a b n ∧ ¬ LinkedRetreat rom x s a b n ∧
      (a = 200 → 120000 ≤ x 201 → x 203 ≤ 120031 →
        (DriftCapAt x 202 211 → ∀ y u, EightDrift rom x s y u → x 211 < 476*256) ∧
        (DriftCapAt x 202 212 → ∀ y u, NineDrift rom x s y u → x 212 < 477*256)) := by
  obtain ⟨route,low,d,x,s,a,b,n,clock,search,room,time,hi,candidate,budget,gap,opening,no,path⟩ :=
    globalLinkedRetreat ok code air feet run fast
  refine ⟨route,low,d,x,s,a,b,n,clock,search,room,time,hi,candidate,budget,gap,opening,no,path,?_⟩
  intro impact edge before
  subst a
  exact ⟨fun cap _ _ series ↦ series.deadline (.inl rfl) code air strip offset
    room.start opening candidate edge cap before,
    fun cap _ _ series ↦ series.deadline (.inr rfl) code air strip offset
      room.start opening candidate edge cap before⟩

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.globalRapidDrift
