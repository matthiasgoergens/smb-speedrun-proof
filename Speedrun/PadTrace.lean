import Speedrun.RawRecovery

namespace Speedrun.Warps.Skid.PadMotion
open Selector NES World11.Accel

private theorem weaker (code : MotionCode rom) (air : Bool) (s : CPU) (reg : Byte)
    {p q : MoveTest} (h : ∀ m a, p m a = true → q m a = true) :
    motion rom air s reg p = true → motion rom air s reg q = true := by
  rw [motion_calls code.calls,motion_calls code.calls]
  split
  · exact execute_mono _ _ _ _ (fun t ↦ h t.ram t.a) _ _ _ _ _
  apply run_mono
  intro m
  exact execute_mono _ _ _ _ (fun t ↦ h t.ram t.a) _ _ _ _ _

/-- Before the first acceleration the saved magnitude can be arbitrary.
Even then animation either keeps the packed speed or clears both bytes. -/
private theorem animated (code : Animation rom) (air : Bool) (s : CPU)
    (seen : before rom air s post = true) :
    ∃ m, (velocity m = velocity s.ram ∨ velocity m = ⟨0,0⟩) ∧ post m = true := by
  unfold before at seen
  split at seen
  · exact ⟨_,.inl rfl,seen⟩
  have ok := code s.ram s.a s.y s.zero s.carry s.negative _ _ _ _ rfl rfl rfl rfl
  obtain ⟨m,matchRam,done⟩ := run_shared ok seen
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq] at matchRam
  refine ⟨m,?_,done⟩
  unfold velocity
  rw [matchRam.2.2.1,matchRam.2.2.2]
  split <;> simp

private theorem tableBytes (run fast turn : Bool) (m : RAM)
    (l : m 0x450 = if run then 216 else 232)
    (r : m 0x456 = if run then 40 else 24)
    (lo : m 0x702 = if turn then (if run then 200 else if fast then 160 else 48)
      else if run then 228 else if fast then 208 else 152)
    (hi : m 0x701 = if turn then 1 else 0) :
    ∃ p h t, p ≠ Pace.swim ∧ limits m = physics false p h false t := by
  refine ⟨if run then .run else .walk,fast,turn,by split <;> decide,?_⟩
  unfold limits
  rw [l,r,lo,hi]
  cases run <;> cases fast <;> cases turn <;> rfl

theorem loose (code : Code rom) (s t u r a h : CPU) (reg : Byte)
    (engine : s.ram 14 ≠ 11) (normal : s.ram 14 ≠ 7) (land : s.ram 0x74e ≠ 0)
    (dry : s.ram 0x704 = 0) (free : s.ram 0x1d ≠ 3)
    (seen : play rom s t u r a h reg post = true) :
    ∃ m air, (velocity m = velocity s.ram ∨ velocity m = ⟨0,0⟩) ∧
      (∃ p fast turn, p ≠ Pace.swim ∧ limits m = physics false p fast false turn) ∧
      (m 12).toNat < 4 ∧ m 0x700 = s.ram 0x700 ∧ m 0x70e = s.ram 0x70e ∧
      coord m = coord s.ram ∧ motion rom air {h with ram := m} reg post = true := by
  let test : Observation := fun _ _ area lr _ _ _ _ mode _ ↦
    decide (area ≠ 0 ∧ lr.toNat < 4 ∧ mode ≠ 7)
  have ok : toSelector rom s t u (observe test) = true := by
    rw [toSelector_exact code.pad code.crouch code.jump s t u test engine land dry free]
    have dir := (inputs s.ram (readInput s.ram) rfl (by simp [readInput])).1
    have small : (prepare s.ram 12).toNat < 4 := by rw [dir]; exact Fin.isLt _
    have area : prepare s.ram 0x74e ≠ 0 := by unfold prepare; split <;> exact land
    have mode : prepare s.ram 14 ≠ 7 := by unfold prepare; split <;> exact normal
    unfold observe test entryImage
    split <;> exact decide_eq_true ⟨area,small,mode⟩
  unfold play at seen
  obtain ⟨raw,matchRam,run⟩ := toSelector_shared ok seen
  simp only [observe,test,decide_eq_true_eq] at matchRam
  have verified := code.select raw r.a r.y r.zero r.carry r.negative matchRam.1
    _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨table,bytes,next⟩ := run_shared verified run
  simp only [Bool.and_eq_true] at next
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq,ite_eq_right matchRam.2.2] at bytes
  obtain ⟨_,left,right,lo,hi⟩ := bytes
  obtain ⟨anim,vel,final⟩ := animated code.animate _ {a with ram := s.ram} next.2
  exact ⟨join s.ram raw table anim,_,vel,tableBytes _ _ _ table left right lo hi,
    matchRam.2.1,rfl,rfl,rfl,final⟩

theorem play_weaker (code : MotionCode rom) (s t u r a h : CPU) (reg : Byte)
    {p q : MoveTest} (imp : ∀ m a, p m a = true → q m a = true) :
    play rom s t u r a h reg p = true → play rom s t u r a h reg q = true := by
  apply toSelector_mono
  intro raw
  apply run_mono
  intro table
  simp only [Bool.and_eq_true]
  rintro ⟨ok,seen⟩
  refine ⟨ok,?_⟩
  unfold before at seen ⊢
  split <;> rename_i cond <;> simp only [cond,↓reduceIte,Bool.false_eq_true] at seen ⊢
  · exact weaker code _ _ _ imp seen
  exact run_mono _ _ _ _ (fun _ ↦ weaker code _ _ _ imp) _ _ _ seen

#print axioms loose

def outcome (x y w : Int) (next : Nat) (saved : Byte) : MoveTest :=
  fun m _ ↦ decide ((m 0x33).toNat = next ∧
    ((coord m = y ∧ (velocity m).units = w ∧ m 0x700 = saved) ∨
      (y ≤ x ∧ 0 ≤ w ∧ w ≤ 255)))

def Update (rom : ROM) (x y v w : Int) (face next : Nat) (old saved : Byte) :=
  ∃ (s t u r a h dir : CPU) (reg : Byte),
    s.ram 14 ≠ 11 ∧ s.ram 14 ≠ 7 ∧ s.ram 0x74e ≠ 0 ∧
    s.ram 0x704 = 0 ∧ (s.ram 0x1d).toNat ≤ 2 ∧ s.ram 0x70e = 0 ∧
    coord s.ram = x ∧ (velocity s.ram).units = v ∧
    (s.ram 0x33).toNat = face ∧ s.ram 0x700 = old ∧
    (256 ≤ v → run rom (.call 0xb14c 0xaf93) (fun m ↦ decide
      (m 0x45 = s.ram 0x45 ∧ (m 0x57 = s.ram 0x57 ∨ s.ram 0x57 = 0))) 7 0xb141 dir = true) ∧
    play rom s t u r a h reg (outcome x y w next saved) = true

def Consistent (v : Int) (old : Byte) :=
  (-10240 ≤ v ∧ v ≤ 10495) ∧ (256 ≤ v → old.toNat = (v/256).natAbs)

theorem Update.travel (code : Code rom) (motionCode : MotionCode rom)
    (call : Update rom x y v w face next old saved)
    (left : 640 ≤ x) (input : Consistent v old) :
    Consistent w saved ∧ w ≤ max v 0 + 456 ∧ y - x ≤ max 0 (16*(w/256)) ∧
    (256 ≤ w → Prior rom v w old saved) := by
  obtain ⟨s,t,u,r,a,h,_,reg,engine,normal,land,dry,state,spring,pos,speed,_,cache,_,seen⟩ := call
  have free : s.ram 0x1d ≠ 3 := by intro bad; rw [bad] at state; contradiction
  obtain ⟨m,air,vel,⟨p,fast,turn,ok,table⟩,raw,prev,gate,start,result⟩ :=
    loose code s t u r a h reg engine normal land dry free seen
  let buttons : Fin 4 := ⟨(m 12 &&& m 0x490).toNat,by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left raw⟩
  have base : (velocity m).units = v ∨ (velocity m).units = 0 := by
    rcases vel with e|e <;> rw [e]
    · exact .inl speed
    exact .inr rfl
  have bounds := input.1
  have bounded : (velocity m).bounded false := by
    unfold Velocity.units at base
    unfold Velocity.bounded speedLimit
    simp
    omega
  obtain ⟨right,final⟩ := nextSpeed_bounded air {h with ram := m} buttons bounded
    ⟨p,fast,false,turn,table⟩
  have prior (positive : 256 ≤ w) : Prior rom v w old saved := by
    refine ⟨{h with ram := m},reg,air,buttons,base,prev.trans cache,right,rfl,?_⟩
    apply weaker motionCode _ _ _ _ result
    intro z b
    simp only [outcome,decide_eq_true_eq]
    grind
  have matchCache (positive : 256 ≤ w) : saved.toNat = (w/256).natAbs := by
    rcases (prior positive).result motionCode positive with eq | ⟨same,keep⟩
    · exact eq
    rw [keep,same]
    exact input.2 (by omega)
  have obs : motion rom air {h with ram := m} reg (fun z _ ↦ decide
      ((coord z = y ∧ (velocity z).units = w) ∨ (y ≤ x ∧ 0 ≤ w ∧ w ≤ 255))) = true := by
    apply weaker motionCode _ _ _ _ result
    intro z b
    simp only [outcome,decide_eq_true_eq]
    grind
  let z := nextSpeed m air buttons
  have gain : z.units ≤ max v 0 + 456 := by
    unfold z nextSpeed
    split
    · omega
    rw [table]
    have := (friction_change _ p fast turn buttons ok bounded).gain
    have adder : (physics false p fast false turn).adder ≤ 456 := by
      cases p <;> cases fast <;> cases turn <;> decide
    omega
  have range : -10240 ≤ z.units ∧ z.units ≤ 10495 := by
    change z.bounded false at final
    unfold Velocity.bounded speedLimit at final
    simp at final
    unfold Velocity.units
    omega
  have units : z.units / 256 = signedByte z.speed := by unfold Velocity.units; omega
  have dist := ((position m).move_correct z.speed).1
  rw [HorizontalPosition.integrate_units,← units] at dist
  unfold coord at obs start pos
  rw [motion_result motionCode air _ reg buttons rfl right
    (fun q u ↦ decide ((q.position.units = y ∧ u.units = w) ∨
      (y ≤ x ∧ 0 ≤ w ∧ w ≤ 255))),decide_eq_true_eq] at obs
  simp only [gate,spring,PlayerX.playerMove,show (0 : Byte).toFin = 0 by rfl,↓reduceIte,
    ← show z = nextSpeed m air buttons from rfl,dist,start,pos] at obs
  exact ⟨⟨by omega,matchCache⟩,by omega,by omega,prior⟩


theorem Update.observed (mc : MotionCode rom) (direction : DirectionBlock rom)
    (call : Update rom x y v w face next old saved) (left : 128*256 ≤ x)
    (input : Consistent v old) (positive : 256 ≤ v) : Observed rom x y v w face next := by
  obtain ⟨s,t,u,r,a,h,dir,reg,engine,normal,land,dry,state,spring,pos,speed,face,
    cache,turn,seen⟩ := call
  let frame : Frame := ⟨coord s.ram,velocity s.ram,(s.ram 0x33).toNat,(s.ram 0x45).toNat,
    (s.ram 0x703).toNat,(s.ram 0x783).toNat+1,false⟩
  have right := positiveDirection direction dir s (turn positive) (by omega)
  refine ⟨s,t,u,r,a,h,reg,frame,?_,?_,rfl,speed,face,spring,pos,left,?_⟩
  · refine ⟨⟨?_,rfl,rfl,rfl⟩,engine,normal,land,dry,?_,rfl⟩
    · change (s.ram 0x700).toNat = ((velocity s.ram).units/256).natAbs
      rw [cache,speed,input.2 positive]
    intro bad
    rw [bad] at state
    contradiction
  · refine ⟨?_,fun _ ↦ congrArg BitVec.toNat right⟩
    change (velocity s.ram).bounded false
    have upper := input.1
    unfold Velocity.units at speed
    unfold Velocity.bounded speedLimit
    simp
    omega
  apply play_weaker mc _ _ _ _ _ _ _ _ seen
  intro m b
  simp only [outcome,decide_eq_true_eq]
  grind

/-- A post-push sequence. Only position, packed velocity, facing and the
saved speed byte connect successive updates. -/
structure Chain (rom : ROM) (x : Nat → Int) (b n : Nat) (v : Nat → Int)
    (f : Nat → Nat) (cache : Nat → Byte) : Prop where
  push : ∃ s : CPU, -40 ≤ signedByte (velocity s.ram).speed ∧ (velocity s.ram).units ≤ 255 ∧
    check rom (fun m ↦ decide (coord m = x b ∧ (velocity m).units = v 0 ∧ m 0x785 = 16))
      36 0xdf4b (s.store 0 2) = true
  left : ∀ j < n, 128*256 ≤ x (b+j)
  calls : ∀ j < n, Update rom (x (b+j)) (x (b+j+1)) (v j) (v (j+1))
    (f j) (f (j+1)) (cache j) (cache (j+1)) ∨
    (x (b+j+1) ≤ x (b+j) ∧ v (j+1) = v j ∧ cache (j+1) = cache j)

theorem Chain.start (wall : ImpedeBlock rom) (c : Chain rom x b n v f cache) :
    0 ≤ v 0 ∧ v 0 ≤ 255 := by
  obtain ⟨s,range,slow,seen⟩ := c.push
  rw [left_push wall s range slow (fun p u t ↦ decide (p = x b ∧ u = v 0 ∧ t = 16)),
      decide_eq_true_eq] at seen
  have := seen.2.1
  omega

theorem Chain.consistent (code : Code rom) (pair : PairCode rom)
    (c : Chain rom x b n v f cache) (hi : j ≤ n) : Consistent (v j) (cache j) := by
  induction j with
  | zero => have := c.start pair.wall; exact ⟨by omega,by omega⟩
  | succ i ih =>
    have := c.left i hi
    rcases c.calls i hi with call | ⟨_,same,keep⟩
    · exact (call.travel code pair.movement (by omega) (ih (by omega))).1
    rw [same,keep]
    exact ih (by omega)

theorem Chain.trace (code : Code rom) (pair : PairCode rom)
    (c : Chain rom x b n v f cache) (len : k ≤ n) : Recovery.Trace x b k v f := by
  have data (j : Nat) (hi : j < k) :
      Recovery.Step (v j) (v (j+1)) (f j) (f (j+1)) ∧
      x (b+j+1) - x (b+j) ≤ max 0 (16*(v (j+1)/256)) := by
    rcases c.calls j (by omega) with call | ⟨back,same,_⟩
    · have left := c.left j (by omega)
      have input := c.consistent code pair (j := j) (by omega)
      have travel := call.travel code pair.movement (by omega) input
      refine ⟨?_,travel.2.2.1⟩
      by_cases positive : 256 ≤ v j
      · have obs := call.observed pair.movement pair.direction left input positive
        obtain ⟨_,step⟩ := obs.call code (i := 1) (by decide)
        exact (step.bounds pair.movement).1
      exact ⟨travel.2.1,by omega,by omega⟩
    exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
  exact ⟨(c.start pair.wall).2,fun j hi ↦ (data j hi).1,fun j hi ↦ (data j hi).2⟩

theorem Chain.samples (code : Code rom) (pair : PairCode rom)
    (c : Chain rom x b n v f cache) (len : k ≤ n) : Samples rom x b v f k := by
  intro j hi _ fast gain
  have pos : 256 ≤ threshold j := by unfold threshold; split <;> decide
  rcases c.calls j (by omega) with call | stopped
  · exact call.observed pair.movement pair.direction (c.left j (by omega))
      (c.consistent code pair (by omega)) (by omega)
  omega

#print axioms Chain.trace

/-- Supply the recovery part of any recorded impact from its own chain. -/
theorem Chain.bump (code : Code rom) (pair : PairCode rom)
    (c : Chain rom x b n v f cache) (len : 21 ≤ n)
    (prev : FreezeSearch.SeriesWith x drift a u count)
    (hit : x (a+1) - x a ≤ 384) (pushes : drift a b) (duration : a+2 ≤ b)
    (camera : w ≤ u - 1 + x (b+15)/256 - x (a+1)/256) :
    FreezeSearch.SeriesWith x drift (b+21) w (count+1) :=
  .bump prev hit pushes duration camera (c.trace code pair len)

/-- The same calls cover both the ordinary series trace and the special
release check. Only a small overshoot needs three more updates. -/
theorem Chain.release (code : Code rom) (pair : PairCode rom)
    (c : Chain rom x 213 k v f cache) (len : 21 ≤ k)
    (extra : n = 576 → x n < 1349*256 → 24 ≤ k)
    (entry : n = 576 → x n < 1348*256+384 → PipeScroll.Entry x a 213 n) :
    WorldStore.ReleaseCheck rom x a 213 n := by
  change PipeScroll.LateRecovery rom x a 213 n
  apply PipeScroll.PadRecovery.project code
  intro final _
  refine ⟨entry final,v,f,c.trace code pair len,fun _ _ _ ↦ ?_⟩
  exact ⟨c.samples code pair (by unfold PipeScroll.probes; split <;> omega),
    fun small ↦ c.trace code pair (extra final small)⟩

#print axioms Chain.release

open WorldStore FreezeSearch

/-- Geometry still needed alongside the linked recovery. The second
contact uses the very same velocity as the chain's second result. -/
structure WallInputs (rom : ROM) (x : Nat → Int) (n a b k : Nat) (v : Nat → Int)
    (evidence : Prop := Skid.Approach rom x a) : Prop where
  left : 466*256 ≤ x (a+1)
  right : x (a+1) < 469*256
  approach : x (a+1) < 468*256 → evidence
  last : LastCheck rom x a b
  second : b ≤ 212 → 474*256 ≤ x (b+2) → x (b+2) < 478*256 →
    WorldStore.SecondProbe rom (x (b+2)) (v 2)
  extra : b = 213 → n = 576 → x n < 1349*256 → 24 ≤ k
  entry : n = 576 → ((b = 213 ∧ x n < 1348*256+384) ∨
    (b = 214 ∧ a ≤ 200 ∧ x n < 1348*256+240)) → PipeScroll.Entry x a b n

theorem Chain.firstWall (code : Code rom) (pair : PairCode rom)
    (c : Chain rom x b k v f cache) (len : 21 ≤ k) (obs : WallInputs rom x n a b k v) :
    WorldStore.FirstWall rom x n a b := by
  refine ⟨obs.left,obs.right,obs.approach,?_,obs.last⟩
  by_cases early : b ≤ 212
  · rw [ReleaseCheck,ite_eq_left early]
    exact fun lo hi ↦ ⟨v,f,c.trace code pair len,obs.second early lo hi⟩
  by_cases late : b = 213
  · subst b
    exact c.release code pair len (obs.extra rfl) (fun final near ↦
      obs.entry final (.inl ⟨rfl,near⟩))
  simp only [ReleaseCheck,ite_eq_right early,ite_eq_right late]
  exact fun tick impact final near ↦ obs.entry final (.inr ⟨tick,impact,near⟩)

/-- Insert a recorded first-wall impact into the series consumed by
FirstWallRoom without requiring a separate recovery trace. -/
theorem Chain.record (code : Code rom) (pair : PairCode rom)
    (c : Chain rom x b k v f cache) (len : 21 ≤ k)
    (prev : SeriesWith x (fun i j ↦ MotionPrefix x i j ∧
      FirstWallCheck rom x s n eventCount i j) a u count)
    (hit : x (a+1) - x a ≤ 384) (motion : MotionPrefix x a b) (duration : a+2 ≤ b)
    (camera : w ≤ u - 1 + x (b+15)/256 - x (a+1)/256)
    (obs : n ≤ 576 → eventCount = 1 → 50 ≤ a → b+21 ≤ n-6 →
      x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 →
      FourTwo.Contender x a b → PipeBudget x a b n → WallInputs rom x n a b k v) :
    SeriesWith x (fun i j ↦ MotionPrefix x i j ∧
      FirstWallCheck rom x s n eventCount i j) (b+21) w (count+1) :=
  c.bump code pair len prev hit ⟨motion,fun short one start stop reach contender budget ↦
    .inl (c.firstWall code pair len (obs short one start stop reach contender budget))⟩
    duration camera

#print axioms Chain.record
end Speedrun.Warps.Skid.PadMotion
