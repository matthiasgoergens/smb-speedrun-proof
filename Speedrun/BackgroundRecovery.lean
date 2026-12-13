import Speedrun.WallRecovery

namespace Speedrun.Warps.Skid.PadMotion
open Selector Selector.Background

/-- Horizontal state shared by the pad and recovery projections. -/
structure EqualMotion (m n : RAM) : Prop where
  pos : coord m = coord n
  speed : velocity m = velocity n
  face : m 0x33 = n 0x33
  cache : m 0x700 = n 0x700
  moving : m 0x45 = n 0x45

theorem EqualMotion.refl (m : RAM) : EqualMotion m m := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem EqualMotion.trans (a : EqualMotion m n) (b : EqualMotion n t) :
    EqualMotion m t :=
  ⟨a.pos.trans b.pos,a.speed.trans b.speed,a.face.trans b.face,a.cache.trans b.cache,
    a.moving.trans b.moving⟩

private theorem cells
    (same : ∀ i ∈ BlockWrites.fields, quiet (.store i) = false → m i = n i) :
    EqualMotion m n := by
  refine ⟨?_,?_,same _ (by decide) rfl,same _ (by decide) rfl,same _ (by decide) rfl⟩
  · simp only [coord,position,same 0x6d (by decide) rfl,same 0x86 (by decide) rfl,
      same 0x400 (by decide) rfl]
  simp only [velocity,same 0x57 (by decide) rfl,same 0x705 (by decide) rfl]

private theorem block (code : Index.Code rom bg hs pcs) (slot : Index.Slot m)
    (entry : a = 0xbced ∨ a = 0xde05) (run : Index.Run rom a m s n t) :
    EqualMotion m n ∧ Index.Slot n := by
  have mem : a ∈ pcs := by
    have h := code.blocks
    simp only [BlockWrites.checked,Bool.and_eq_true,List.contains_iff_mem] at h
    rcases entry with rfl|rfl
    · exact h.1.1.1
    · exact h.1.1.2
  have blank : Index.pre a false = {} := by rcases entry with rfl|rfl <;> rfl
  have start : Index.Fits (Index.pre a false) m s := by
    rw [blank]
    refine ⟨?_,trivial,?_,?_,slot⟩ <;> simp <;> omega
  have h := Index.project code.blocks code.index code.jump run mem false rfl start
  exact ⟨cells (fun i field _ ↦ BlockWrites.preserves_cell code.blocks code.jump h.1 mem i field),
    h.2.2.2.2.2⟩

private theorem ordinary (code : Index.Code rom bg hs pcs) (slot : Index.Slot m)
    (ok : quiet e = true) (step : Index.action rom m n e) :
    EqualMotion m n ∧ Index.Slot n := by
  cases e with
  | pass => change n = m at step; subst n; exact ⟨.refl _,slot⟩
  | transfer => contradiction
  | store a =>
    obtain ⟨b,rfl⟩ := step
    simp [quiet] at ok
    constructor
    · apply cells
      intro i _ field
      simp [quiet] at field
      simp [write]
      grind
    unfold Index.Slot at *
    simp [write]
    grind
  | call a =>
    have ne : a ≠ 0xdf4b := by intro eq; subst a; revert ok; decide
    simp only [Index.action,Index.invoke,ite_eq_right ne] at step
    split at step
    · obtain ⟨_,_,run⟩ := step
      exact block code slot (by assumption) run
    rename_i other
    simp only [quiet,List.contains_iff_mem,List.mem_cons] at ok
    have mem := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp code.calls).1 a
      (ok.resolve_left (by grind))
    have same := preserves_cell code.calls step (List.contains_iff_mem.mp mem)
    exact ⟨cells (fun i _ ↦ same i),by unfold Index.Slot; rw [← same _ rfl]; exact slot⟩


/-- The only possible change to the tracked fields is a single
terminal wall call. Its input RAM comes from the execution. -/
def WallExit (rom : ROM) (m n : RAM) :=
  ∃ t : CPU, EqualMotion m t.ram ∧ ∀ test, check rom test 36 0xdf4b t = test n

private theorem terminalWall (step : Index.invoke rom 0xdf4b m n) :
    WallExit rom m n := by
  simp only [Index.invoke,↓reduceIte] at step
  obtain ⟨s,rfl,out⟩ := step
  exact ⟨s,.refl _,out⟩

def ReachesWall (es : List Event) :=
  .call 0xdf4b ∈ es ∨ .transfer 0xdf4b ∈ es

theorem projectBackground (code : Index.Code rom bg hs pcs)
    (path : Background.Path rom 0xdc64 es) (normal : BlockWrites.OrdinaryOrCoin es)
    (slot : Index.Slot m) (run : Index.Execution rom es m n) :
    (EqualMotion m n ∧ ¬ ReachesWall es) ∨ (WallExit rom m n ∧ ReachesWall es) := by
  have ok := safe code.background path
  clear path
  induction ok generalizing m with
  | done => cases run; exact .inl ⟨.refl _,by simp [ReachesWall]⟩
  | @helper firstEvent tail good _ ih =>
    cases run with
    | step first rest =>
      obtain ⟨eq,mid⟩ := ordinary code slot good first
      have noCall : firstEvent ≠ .call 0xdf4b := by intro h; rw [h] at good; contradiction
      have noTail : firstEvent ≠ .transfer 0xdf4b := by intro h; rw [h] at good; contradiction
      have same : ReachesWall (firstEvent::tail) ↔ ReachesWall tail := by
        simp [ReachesWall,Ne.symm noCall,Ne.symm noTail]
      rw [same]
      rcases ih (fun a h ↦ normal a (List.mem_cons_of_mem _ h)) mid rest with
        ⟨keep,none⟩|⟨⟨s,before,out⟩,hit⟩
      · exact .inl ⟨eq.trans keep,none⟩
      exact .inr ⟨⟨s,eq.trans before,out⟩,hit⟩
  | wall =>
    cases run with
    | step first rest =>
      cases rest
      exact .inr ⟨terminalWall first,by simp [ReachesWall]⟩
  | @exit a _ =>
    cases run with
    | step first rest =>
      cases rest
      rcases normal a (by simp) with rfl|rfl
      · exact .inr ⟨terminalWall first,by simp [ReachesWall]⟩
      simp only [Index.action,Index.invoke,show (0xde05 : Nat) ≠ 0xdf4b by decide,
        or_true,↓reduceIte] at first
      obtain ⟨_,_,call⟩ := first
      exact .inl ⟨(block code slot (.inr rfl) call).1,by simp [ReachesWall]⟩

/-- A rightward push from the left wall always leaves this signature.
An untouched timer at 16 alone does not identify a push. -/
def PushMark (n : RAM) := n 0 = 0 ∧ n 0x785 = 16 ∧ n 0x57 = 0

theorem WallExit.fields (wall : ImpedeBlock rom) (exit : WallExit rom m n) :
    m 0x33 = n 0x33 ∧ m 0x700 = n 0x700 ∧ (velocity m).force = (velocity n).force := by
  obtain ⟨s,eq,out⟩ := exit
  let test := fun f c v : Byte ↦ decide (f = n 0x33 ∧ c = n 0x700 ∧ v = n 0x705)
  have h := out (fun r ↦ test (r 0x33) (r 0x700) (r 0x705))
  rw [handlerKeeps wall s test] at h
  simp only [test,and_self,decide_true,decide_eq_true_eq] at h
  rw [eq.face,eq.cache,eq.speed]
  exact ⟨h.1,h.2.1,congrArg BitVec.toFin h.2.2⟩

theorem WallExit.contact (wall : ImpedeBlock rom) (exit : WallExit rom m n)
    (after : ¬ PushMark n) :
    Contact rom (coord m) (velocity m).units (coord n) (velocity n).units := by
  obtain ⟨s,eq,out⟩ := exit
  rw [eq.pos,eq.speed]
  by_cases valid : s.ram 0 = 1 ∨ n 0x785 ≠ 16
  · exact .inr ⟨s,rfl,rfl,by rw [out]; exact decide_eq_true ⟨rfl,rfl,valid⟩⟩
  have ne : s.ram 0 ≠ 1 := fun h ↦ valid (.inl h)
  have branch : inv (equal (s.ram 0 - 1) 0) = true := by
    generalize s.ram 0 = b at ne ⊢
    revert b
    decide +kernel
  have matchOut := out (fun r ↦ decide (coord r = coord n ∧ (velocity r).units = (velocity n).units ∧
    r 0 = n 0 ∧ r 0x785 = n 0x785 ∧ r 0x57 = n 0x57))
  rw [wall] at matchOut
  simp only [choose,branch,↓reduceIte,and_self,decide_true] at matchOut
  split at matchOut
  · obtain ⟨pos,vel,_⟩ := of_decide_eq_true matchOut
    exact .inl ⟨pos,vel⟩
  obtain ⟨_,_,zero,timer,speed⟩ := of_decide_eq_true matchOut
  exact (after ⟨zero.symm,timer.symm,speed.symm⟩).elim

#print axioms projectBackground
#print axioms WallExit.contact

/-- The observed mark is exact on wall exits, including selector
values other than 1 and 2. The subtraction wraps at speed byte $80,
so the signed interpretation needs its stated lower bound. -/
theorem wallMark (wall : ImpedeBlock rom) (s : CPU) {n : RAM}
    (out : ∀ test, check rom test 36 0xdf4b s = test n)
    (range : -40 ≤ NES.signedByte (velocity s.ram).speed) :
    PushMark n ↔ s.ram 0 ≠ 1 ∧ (velocity s.ram).units ≤ 255 := by
  have h := out (fun r ↦ r 0 == 0 && r 0x785 == 16 && r 0x57 == 0)
  have branch : inv (equal (s.ram 0 - 1) 0) = true ↔ s.ram 0 ≠ 1 := by
    generalize s.ram 0 = b
    revert b
    decide +kernel
  have sign (b : Byte) (lo : -40 ≤ NES.signedByte b.toFin) :
      inv (b-1).msb = true ↔ 0 < NES.signedByte b.toFin := by
    revert b
    decide +kernel
  have speed : inv (s.ram 0x57 - 1).msb = true ↔ 255 < (velocity s.ram).units := by
    rw [sign _ range]
    simp only [velocity,NES.Velocity.units,BitVec.val_toFin]
    omega
  have same (m : RAM) (d : Byte) (a : Nat) (ne : a ≠ 0x490) : blockSide m d a = m a := by
    simp [blockSide,write,ne]
  have fields (a b : Byte) :
      push s.ram a b 0 = b ∧ push s.ram a b 0x785 = 16 ∧ push s.ram a b 0x57 = 0 :=
    ⟨rfl,rfl,rfl⟩
  rw [wall] at h
  simp only [choose,branch,speed,same _ _ 0 (by decide),same _ _ 0x785 (by decide),
    same _ _ 0x57 (by decide),(fields _ _).1,(fields _ _).2.1,(fields _ _).2.2] at h
  have zero (e : s.ram 0x57 = 0) : (velocity s.ram).units ≤ 255 := by
    simp [velocity,NES.Velocity.units,NES.signedByte,e]
    omega
  unfold PushMark
  repeat' split at h
  all_goals
    have hh := Bool.eq_iff_iff.mp h
    simp at hh
    grind

/-- A marked terminal wall can supply the push at the start of
the recovery chain, without guessing the selector value. -/
theorem WallExit.start (wall : ImpedeBlock rom) (exit : WallExit rom m n)
    (mark : PushMark n) (range : -40 ≤ NES.signedByte (velocity m).speed) :
    ∃ s : CPU, -40 ≤ NES.signedByte (velocity s.ram).speed ∧ (velocity s.ram).units ≤ 255 ∧
      check rom (fun r ↦ decide (coord r = coord n ∧
        (velocity r).units = (velocity n).units ∧ r 0x785 = 16))
        36 0xdf4b (s.store 0 2) = true := by
  obtain ⟨s,eq,out⟩ := exit
  rw [eq.speed] at range
  obtain ⟨side,slow⟩ := (wallMark wall s out range).mp mark
  refine ⟨s,range,slow,?_⟩
  have h := out (fun r ↦ decide (coord r = coord n ∧
    (velocity r).units = (velocity n).units ∧ r 0x785 = 16))
  have branch : inv (equal (s.ram 0 - 1) 0) = true := by
    generalize s.ram 0 = b at side ⊢
    revert b
    decide +kernel
  rw [wall] at h ⊢
  simp only [choose,branch,show (s.store 0 2).ram 0 = 2 by rfl,
    show inv (equal ((2:Byte)-1) 0) = true by simp [inv,equal],↓reduceIte,mark.2.1,and_self,decide_true] at h ⊢
  exact h

#print axioms WallExit.start

theorem WallExit.direction (wall : ImpedeBlock rom) (exit : WallExit rom m n) :
    m 0x45 = n 0x45 ∧ (m 0x57 = n 0x57 ∨ n 0x57 = 0) := by
  obtain ⟨s,eq,out⟩ := exit
  have old : m 0x57 = s.ram 0x57 := BitVec.eq_of_toFin_eq
    (congrArg NES.Velocity.speed eq.speed)
  rw [eq.moving,old]
  let test := fun r : RAM ↦ decide (s.ram 0x45 = r 0x45 ∧ (s.ram 0x57 = r 0x57 ∨ r 0x57 = 0))
  have h : check rom test 36 0xdf4b s = true := by
    rw [wall]
    simp only [choose]
    repeat' split
    all_goals first | exact decide_eq_true ⟨rfl,.inl rfl⟩ | exact decide_eq_true ⟨rfl,.inr rfl⟩
  rw [out] at h
  exact of_decide_eq_true h

structure Collision (rom : ROM) (m n : RAM) (es : List Event) : Prop where
  path : Background.Path rom 0xdc64 es
  normal : BlockWrites.OrdinaryOrCoin es
  slot : Index.Slot m
  run : Index.Execution rom es m n

theorem Collision.released (pair : PairCode rom) (h : Collision rom m n es)
    (after : ReachesWall es → ¬ PushMark n) :
    Contact rom (coord m) (velocity m).units (coord n) (velocity n).units ∧
    m 0x33 = n 0x33 ∧ m 0x700 = n 0x700 ∧ Scroll.Stable m n := by
  obtain ⟨_,_,_,code⟩ := pair.bump.index
  rcases projectBackground code h.path h.normal h.slot h.run with ⟨same,_⟩ | ⟨exit,hit⟩
  · exact ⟨.inl ⟨same.pos,congrArg NES.Velocity.units same.speed⟩,same.face,same.cache,
      same.moving,.inl (BitVec.eq_of_toFin_eq (congrArg NES.Velocity.speed same.speed))⟩
  have fields := exit.fields pair.wall
  exact ⟨exit.contact pair.wall (after hit),fields.1,fields.2.1,exit.direction pair.wall⟩

theorem Collision.wallExit (pair : PairCode rom) (h : Collision rom m n es)
    (wall : ReachesWall es) : WallExit rom m n := by
  obtain ⟨_,_,_,code⟩ := pair.bump.index
  rcases projectBackground code h.path h.normal h.slot h.run with ⟨_,miss⟩ | ⟨exit,_⟩
  · exact (miss wall).elim
  exact exit

#print axioms Collision.released
end Speedrun.Warps.Skid.PadMotion
