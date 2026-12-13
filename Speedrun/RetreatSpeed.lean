import Speedrun.RetreatBand

namespace Speedrun.Warps.Skid
open Selector NES Offsets

/-- A near-edge impact spends at least 256 on the impact itself,
leaving at most 208 of the running budget on all prior moves. -/
theorem retreatApproach (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (lo : 50 ≤ i) (hi : i < 200) :
    2048 ≤ x i ∧ 432 ≤ x (i+1) - x i := by
  have early := opening.cost
  have cap := candidate.2.2.2
  have time := candidate.1.2.2.1
  have hit := candidate.1.1
  have before := mono cap lo (by omega)
  have after := mono cap (by omega : i+1 ≤ 200) (by omega)
  have move := cap i (by omega)
  unfold lost at *
  simp only [Nat.reduceAdd] at hit
  omega

/-- Observe the saved magnitude after position integration. Subsequent
corrections may reduce X. Preserve just the cache between calls. -/
def ApproachMove (rom : ROM) (x z : Int) (before after : Byte) (air : Bool) (raw : Byte) :=
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4),
    coord s.ram = x ∧ s.ram 0x700 = before ∧ s.ram 12 = raw ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧ (s.ram 0x456).toNat < 128 ∧
    motion rom air s reg (fun m _ ↦ decide (m 0x700 = after ∧ z ≤ coord m)) = true

private theorem travelHigh (code : MotionCode rom) (s : CPU) (reg : Byte)
    (safe : 2048 ≤ coord s.ram) (gain : 432 ≤ z - coord s.ram)
    (seen : moveCheck rom s reg (fun m _ ↦ decide (m 0x700 = after ∧ z ≤ coord m)) = true) :
    s.ram 0x700 = after ∧ 27 ≤ (magnitude (s.ram 0x57)).toNat := by
  rw [move_model code.entry code.move] at seen
  by_cases skip : s.ram 0x70e = 0
  case neg =>
    simp only [finalRAM,skip,↓reduceIte,decide_eq_true_eq] at seen
    omega
  simp only [finalRAM,skip,↓reduceIte,show (0 : Byte).toFin = 0 by rfl,
    PlayerX.playerMove,decide_eq_true_eq] at seen
  let p := position s.ram
  let v := (s.ram 0x57).toFin
  have finish : z ≤ (p.move v).1.position.units := by
    simpa [coord,moveOutput,moved,position,write,p,v] using seen.2
  have beginPos : p.position.units = coord s.ram := rfl
  have travel := (p.move_correct v).1
  rw [HorizontalPosition.integrate_units] at travel
  have speed : -128 ≤ signedByte v ∧ signedByte v ≤ 127 := by
    unfold signedByte
    split <;> omega
  have forward : 27 ≤ signedByte v := by omega
  refine ⟨seen.1,?_⟩
  change 27 ≤ (signedByte v).natAbs % 256
  omega

theorem ApproachMove.refresh (code : MotionCode rom)
    (move : ApproachMove rom x z before after air raw)
    (safe : 2048 ≤ x) (gain : 432 ≤ z - x) :
    27 ≤ after.toNat ∨ (air = true ∧ raw = 0 ∧ before = after) := by
  obtain ⟨s,reg,buttons,rfl,rfl,rfl,filter,cap,seen⟩ := move
  rw [motion_calls code.calls] at seen
  split at seen
  · rename_i coast
    simp only [facing,coast.1,true_or,↓reduceIte] at seen
    exact .inr ⟨coast.1,coast.2,(travelHigh code _ reg safe gain seen).1⟩
  have same (j : Nat) (h : j ≠ 0x33) : facing s.ram air j = s.ram j := by
    unfold facing
    split <;> simp [write,h]
  have mask : (s.ram 12 &&& facing s.ram air 0x490).toNat = buttons.val := by
    rw [same _ (by decide)]; exact filter
  have right : (facing s.ram air 0x456).toNat < 128 := by
    rw [same _ (by decide)]; exact cap
  rw [friction_model code.friction _ buttons _ mask right] at seen
  have keep (w : Velocity) : coord (saveVelocity (facing s.ram air) w) = coord s.ram := by
    simp [coord,position,saveVelocity,write,same]
  dsimp only at seen
  obtain ⟨eq,bound⟩ := travelHigh code _ reg (by rw [keep]; exact safe)
    (by rw [keep]; exact gain) seen
  left
  rw [← eq]
  exact bound

/-- A suffix of the approach before take-off. Start at any known
high magnitude or include one call that cannot take the bypass. -/
def ApproachCache (rom : ROM) (x : Nat → Int) (saved : Byte) :=
  ∃ (p j : Nat) (m : Nat → Byte) (air : Nat → Bool) (raw : Nat → Byte),
    50 ≤ p ∧ p ≤ j ∧ j ≤ 200 ∧ m j = saved ∧
    (∀ t, p ≤ t → t < j → ApproachMove rom (x t) (x (t+1)) (m t) (m (t+1)) (air t) (raw t)) ∧
    (27 ≤ (m p).toNat ∨ ∃ t, p ≤ t ∧ t < j ∧ (air t = false ∨ raw t ≠ 0))

theorem ApproachCache.high (code : MotionCode rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x 200 b)
    (edge : 120000 ≤ x 201) (cache : ApproachCache rom x saved) : 27 ≤ saved.toNat := by
  obtain ⟨p,j,m,air,raw,lo,order,hi,rfl,calls,seed⟩ := cache
  have refresh (t : Nat) (l : p ≤ t) (h : t < j) := by
    obtain ⟨safe,gain⟩ := retreatApproach start opening candidate edge (by omega : 50 ≤ t) (by omega)
    exact (calls t l h).refresh code safe gain
  obtain ⟨i,li,ij,initial⟩ : ∃ i, p ≤ i ∧ i ≤ j ∧ 27 ≤ (m i).toNat := by
    rcases seed with good | ⟨t,l,h,active⟩
    · exact ⟨p,by omega,order,good⟩
    refine ⟨t+1,by omega,h,?_⟩
    rcases refresh t l h with good | ⟨fly,neutral,_⟩
    · exact good
    simp [fly,neutral] at active
  suffices ∀ k, i ≤ k → k ≤ j → 27 ≤ (m k).toNat from this j ij (by omega)
  intro k le
  induction le with
  | refl => exact fun _ ↦ initial
  | @step t lt ih =>
    intro bound
    change i ≤ t at lt
    rcases refresh t (by omega) bound with good | ⟨_,_,eq⟩
    · exact good
    rw [Nat.succ_eq_add_one,← eq]
    exact ih (by omega)

/-- Follow the cached speed into a dry jump. Link only the saved fall
rate to the first of the nine large resets. -/
def RetreatLaunch (rom : ROM) (x y u : Nat → Int) :=
  ∃ (s : CPU) (g : Byte), ApproachCache rom x (s.ram 0x700) ∧
    s.ram 0x704 = 0 ∧ s.ram 0x1d ≠ 3 ∧ Selector.launch s.ram = true ∧
    run rom (.before 0xb51c) (fun m ↦ m 0x70a == g) 80 0xb450 s = true ∧
    Air.Step rom (y 203) (u 203) (y 204) (u 204) g.toNat

theorem RetreatLaunch.increment (code : PairCode rom) (air : Air.Code rom)
    (gravity : PlayerGravity rom) (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (down : 0 ≤ u 203) (next : 0 ≤ u 204)
    (path : RetreatLaunch rom x y u) : min 1024 (u 203 + 144) ≤ u 204 := by
  obtain ⟨cpu,g,cache,dry,free,pressed,seen,step⟩ := path
  have high := cache.high code.movement start opening candidate edge
  have fast : launchClass (cpu.ram 0x700) = .fast := by
    unfold launchClass
    simp only [BitVec.lt_def,show (16 : Byte).toNat = 16 by rfl,
      show (25 : Byte).toNat = 25 by rfl]
    split <;> first | rfl | omega | split <;> first | rfl | omega
  let test : LaunchTest := fun _ _ _ _ saved ↦ saved == g
  have launch := launch_model code.jump cpu dry free pressed test
  change run rom (.before 0xb51c) (Selector.vertical test) 80 0xb450 cpu = true at seen
  rw [launch,fast] at seen
  have force : g = 144 := (beq_iff_eq.mp (show (144 : Byte) == g from seen)).symm
  have bound := (step.integrate air code.movement down).afterWrap gravity down next
  rw [force,show (144 : Byte).toNat = 144 by rfl] at bound
  split at bound <;> omega

theorem RetreatLaunch.speed (code : PairCode rom) (air : Air.Code rom)
    (gravity : PlayerGravity rom) (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (down : 0 ≤ u 203) (next : 0 ≤ u 204)
    (path : RetreatLaunch rom x y u) : 144 ≤ u 204 := by
  have := path.increment code air gravity start opening candidate edge down next
  omega

/-- The first gravity call alone suffices. Even granting the weakest
permitted gravity for all seven later moves, the last probe is too low. -/
theorem RetreatBand.noFast (band : RetreatBand x v y u 201 212 row)
    (resets : ∀ t, 203 ≤ t → t ≤ 211 → LargeReset x v t)
    (fast : 0 ≤ u 203 → 0 ≤ u 204 → 144 ≤ u 204) : False := by
  obtain ⟨low,high,down,steps⟩ := band.span 203 211 (by decide) (by decide) (by decide)
    (resets 203 (by decide) (by decide)) (resets 211 (by decide) (by decide))
  obtain ⟨advance,gain⟩ := steps 203 (by decide) (by decide)
  simp only [Nat.reduceAdd] at advance gain
  have speed := fast down (by omega)
  have distance := fallTravel.bound (by decide : 204+7 ≤ 211) (by decide : (0:Int) ≤ 144)
    speed (fun t l h ↦ steps t (by omega) h)
  rw [show fallTravel 7 144 = 3024 by decide] at distance
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.RetreatLaunch.speed
#print axioms Speedrun.Warps.Skid.RetreatBand.noFast
#print axioms Speedrun.Warps.Skid.ApproachCache.high
#print axioms Speedrun.Warps.Skid.ApproachMove.refresh

namespace Speedrun.Warps.WorldStore
open Skid

/-- A single side retreat under the early-room budget. Only the
otherwise surviving schedule needs evidence about the launch. -/
def FallingRetreat (rom : Selector.ROM) (x : Nat → Int) (a b n : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧ 477*256 ≤ x b ∧
  PipeScroll.FullTail rom x a b n ∧
  ∃ v f d y u row, v (a+1) ≤ (255 : Int) ∧ BurstSteps x v f (a+1) b ∧
    a+1 ≤ d ∧ d < b ∧ SideRetreat rom x v d ∧ RetreatBand x v y u (a+1) b row ∧
    (a = 200 → b = 212 → n = 576 → d = 202 → 120000 ≤ x 201 →
      (∀ t, 203 ≤ t → t ≤ 211 → LargeReset x v t) → RetreatLaunch rom x y u)

theorem FallingRetreat.excluded (code : ContactCode rom) (air : Air.Code rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (route : FallingRetreat rom x a b n) : False := by
  obtain ⟨left,right,far,tail,v,f,d,y,u,row,start,steps,lo,hi,side,band,path⟩ := route
  obtain ⟨rfl,rfl,rfl,rfl,edge,_,_,_,_,_,_,_,resets,_⟩ :=
    retreatNecessary code room short candidate opening budget camera left right far
      steps start tail lo hi side band
  have launch := path rfl rfl rfl rfl edge resets
  exact band.noFast resets (fun down next ↦ launch.speed code.pair air code.gravity
    room.start opening candidate edge down next)

/-- The unclassified search keeps every off-route alternative. Any
faster projection has a main-room contender evading both the original
contact checks and the cache and gravity argument. -/
theorem globalRetreat (ok : Sound step) (code : ContactCode rom) (air : Air.Code rom)
    (feet : ClearFeet rom) (run : SearchRun step ws es axe) (fast : axe < 17865) :
    ws = target ∧ 17844 ≤ axe ∧ ∃ (d : Direct axe), ∃ x a b n,
      FastClocks d ∧ FourTwo.Search d.runFour 1 x ∧ FreezeSearch.Room x n 1 ∧
      n+475 ≤ d.runFour ∧ d.runFour ≤ 1051 ∧ FourTwo.Contender x a b ∧
      PipeBudget x a b n ∧ Outstanding rom x a b n ∧ ¬ FallingRetreat rom x a b n := by
  obtain ⟨route,_,low,d,x,s,a,b,n,_,_,_,clock,_,hi,search,opening,_,_,time,room,
    camera,candidate,budget,_,_,_,_,gap⟩ :=
    globalContact ok run fast code.pair code.side code.floor code.brick code.clear feet
      code.gate code.loop code.column code.gravity code.coin
  exact ⟨route,low,d,x,a,b,n,clock,search,room,time,hi,candidate,budget,gap,
    fun path ↦ path.excluded code air room (by omega) candidate opening budget camera⟩

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.FallingRetreat.excluded
#print axioms Speedrun.Warps.WorldStore.globalRetreat
