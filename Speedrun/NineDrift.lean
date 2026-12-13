import Speedrun.RetreatFlight
import Speedrun.RapidWindow

namespace Speedrun.Warps.Skid
open Selector NES

theorem LinkedJump.initial (tree : JumpTree rom) (gravity : PlayerGravity rom)
    (jump : LinkedJump rom x s y u) : u 203 ≤ 1295 := by
  obtain ⟨j,cpu,out,v,dry,free,pressed,entry,initial,final,steps,_⟩ := jump
  have history (k : Nat) (h : k ≤ 204-j) : DryHistory rom (v k) (out 0x70a).toNat := by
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
  have := (history _ (Nat.le_refl _)).tight tree gravity
  omega

/-- The nine probes can initially be in different rows. The saved rate
only needs to survive until the first falling call. -/
structure NineDrift (rom : ROM) (x : Nat → Int) (s : Nat → World11.Accel.Frame)
    (y u : Nat → Int) : Prop where
  jump : LinkedJump rom x s y u
  probe : ∀ t, 203 ≤ t → t ≤ 211 → RapidStep rom (x t) (x (t+1)) (y t) (u t)
  fall : ∀ t, 204 ≤ t → t < 211 → 0 ≤ u t → u t ≤ 1807 → 1280 ≤ y t%4096 →
    ∃ g, 96 ≤ g ∧ g ≤ 144 ∧ Integrate rom (y t) (u t) (y (t+1)) (u (t+1)) g

theorem NineDrift.blocked (code : WorldStore.ContactCode rom) (air : Air.Code rom)
    (strip : StripCode rom) (offset : OffsetCode rom)
    (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (path : NineDrift rom x s y u)
    (rapid : ∀ t, 203 ≤ t → t ≤ 211 → 33 ≤ x (t+1)-x t ∧
      463*256 ≤ x (t+1) ∧ x (t+1) < 479*256) : False := by
  have foot (t : Nat) (lo : 203 ≤ t) (hi : t ≤ 211) := by
    obtain ⟨gain,left,right⟩ := rapid t lo hi
    exact (path.probe t lo hi).foot code.pair.movement code.pair.wall code.loop
      code.column strip code.gate offset gain left right
  have move (t : Nat) (lo : 203 ≤ t) (hi : t < 211) (cap : u t ≤ 1807) :
      y (t+1) = y t + u t ∧ FallUpdate (u t) (u (t+1)) := by
    obtain ⟨height,down,band⟩ := foot t lo (by omega)
    have link : ∃ g, 96 ≤ g ∧ g ≤ 144 ∧ Integrate rom (y t) (u t) (y (t+1)) (u (t+1)) g := by
      by_cases first : t = 203
      · subst t
        obtain ⟨j,cpu,out,v,dry,free,pressed,entry,_,_,_,_,call⟩ := path.jump
        let test : LaunchTest := fun _ _ _ _ g ↦ decide (96 ≤ g.toNat ∧ g.toNat ≤ 144)
        have valid : initBytes test (launchClass (cpu.ram 0x700)) = true := by
          cases launchClass (cpu.ram 0x700) <;> decide
        rw [← launch_model code.pair.jump cpu dry free pressed test,entry] at valid
        exact ⟨_,(of_decide_eq_true valid).1,(of_decide_eq_true valid).2,
          call.integrate air code.pair.movement down⟩
      exact path.fall t (by omega) hi down cap band
    obtain ⟨g,low,high,call⟩ := link
    obtain ⟨pos,speed⟩ := call.descendAtFoot code.gravity height down (by omega)
    exact ⟨pos,by unfold FallUpdate; omega⟩
  have initial := path.jump.initial code.pair.jump code.gravity
  have stay := probeRow (n := 8) (y := fun i ↦ y (203+i)) (v := fun i ↦ u (203+i))
    (by decide) (fun i h ↦ (foot (203+i) (by omega) (by omega)).2.2)
    (fun i h ↦ (foot (203+i) (by omega) (by omega)).2.1)
    (by simp; omega) (by simp; omega)
    (fun i h ↦ move (203+i) (by omega) (by omega))
  have first := stay 0 (by decide)
  have last := stay 8 (by decide)
  simp only [Nat.reduceAdd] at first last
  have step (t : Nat) (lo : 203 ≤ t) (hi : t < 211) :
      y t + u t ≤ y (t+1) ∧ min 1024 (u t + 96) ≤ u (t+1) := by
    have bound := (stay (t-203) (by omega)).2.2
    rw [show 203+(t-203) = t by omega] at bound
    obtain ⟨pos,update⟩ := move t lo hi (by omega)
    unfold FallUpdate at update
    omega
  have down := (foot 203 (by decide) (by decide)).2.1
  have slow := ((bandSpan 203 211 (by decide) (Int.le_refl 96) down (by omega)
    step).2.2.2 (by decide)).2.1
  have launch := path.jump.launch code.pair code.gravity start opening candidate edge ⟨down,by omega⟩
  have speed := launch.speed code.pair air code.gravity start opening candidate edge
    down (foot 204 (by decide) (by decide)).2.1
  have distance := fallTravel.bound (by decide : 204+7 ≤ 211) (by decide : (0:Int) ≤ 144)
    speed (fun t l h ↦ step t (by omega) h)
  rw [show fallTravel 7 144 = 3024 by decide] at distance
  have := step 203 (by decide) (by decide)
  simp only [Nat.reduceAdd] at this
  omega

/-- Endpoints alone force all nine checks to be rapid. No reset labels
or constraints on the first two drift moves are needed. -/
theorem NineDrift.deadline (code : WorldStore.ContactCode rom) (air : Air.Code rom)
    (strip : StripCode rom) (offset : OffsetCode rom)
    (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (path : NineDrift rom x s y u) (cap : DriftCapAt x 202 212)
    (before : x 203 ≤ 120031) : x 212 < 477*256 := by
  apply Int.lt_of_not_ge
  intro far
  have bound (i j : Nat) (lo : 203 ≤ i) (order : i ≤ j) (hi : j ≤ 212) :
      x j - x i ≤ 256*((j:Int)-i) := by
    induction order with
    | refl => omega
    | @step k le ih =>
      change i ≤ k at le
      have := ih (by omega)
      have := cap k (by omega) (by omega)
      rw [Nat.succ_eq_add_one]
      omega
  apply path.blocked code air strip offset start opening candidate edge
  intro t l h
  have gain := slipAt cap (t := t) l (by omega)
  unfold slip at gain
  simp only [Nat.reduceAdd] at gain
  have := bound 203 (t+1) (by omega) (by omega) (by omega)
  have := bound (t+1) 212 (by omega) (by omega) (by omega)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.NineDrift.blocked

#print axioms Speedrun.Warps.Skid.NineDrift.deadline

namespace Speedrun.Warps.WorldStore
open Skid

theorem globalNineDrift (ok : Sound step) (code : ContactCode rom) (air : Air.Code rom)
    (strip : StripCode rom) (offset : OffsetCode rom)
    (feet : ClearFeet rom) (run : SearchRun step ws es axe) (fast : axe < 17865) :
    ws = target ∧ 17844 ≤ axe ∧ ∃ (d : Direct axe), ∃ x s a b n,
      FastClocks d ∧ FourTwo.Search d.runFour 1 x ∧ FreezeSearch.Room x n 1 ∧
      n+475 ≤ d.runFour ∧ d.runFour ≤ 1051 ∧ FourTwo.Contender x a b ∧
      PipeBudget x a b n ∧ Outstanding rom x a b n ∧ Drop.Opening x s ∧
      ¬ FallingRetreat rom x a b n ∧ ¬ LinkedRetreat rom x s a b n ∧
      (a = 200 → 120000 ≤ x 201 → x 203 ≤ 120031 →
        DriftCapAt x 202 212 → ∀ y u, NineDrift rom x s y u → x 212 < 477*256) := by
  obtain ⟨route,low,d,x,s,a,b,n,clock,search,room,time,hi,candidate,budget,gap,opening,no,path⟩ :=
    globalLinkedRetreat ok code air feet run fast
  refine ⟨route,low,d,x,s,a,b,n,clock,search,room,time,hi,candidate,budget,gap,opening,no,path,?_⟩
  intro impact edge before cap y u series
  subst a
  exact series.deadline code air strip offset room.start opening candidate edge cap before

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.globalNineDrift
