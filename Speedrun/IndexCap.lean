import Speedrun.IndexProof

namespace Speedrun.Selector.Index
open Background BlockWrites

abbrev Slot (m : RAM) := (m 0x3ee).toNat ≤ 1

structure Code (r : ROM) (bg hs pcs : List Nat) : Prop where
  background : certificate r bg = true
  calls : coverage r hs = true
  blocks : BlockWrites.checked r pcs = true
  index : Index.checked r pcs = true
  jump : Head.SafeDispatch r
  wall : ImpedeBlock r

/-- Include the returned RAM at a wall correction to track the slot
through the whole background invocation, even on a tail exit. -/
def invoke (r : ROM) (a : Nat) (m n : RAM) :=
  if a = 0xdf4b then
    ∃ s : CPU, s.ram = m ∧ ∀ test, check r test 36 0xdf4b s = test n
  else if a = 0xbced ∨ a = 0xde05 then ∃ s t, Run r a m s n t
  else Returns r a m n

def action (r : ROM) (m n : RAM) : Event → Prop
  | .call a | .transfer a => invoke r a m n
  | e => effect r (BlockWrites.helper r) m n e

inductive Execution (r : ROM) : List Event → RAM → RAM → Prop where
  | done : Execution r [] m m
  | step : action r m n e → Execution r es n z → Execution r (e::es) m z

private theorem block {r : ROM} (code : Code r bg hs pcs) (slot : Slot m)
    (entry : a = 0xbced ∨ a = 0xde05) (run : Run r a m s n t) :
    Trace r a m n ∧ Slot n := by
  have mem : a ∈ pcs := by
    have h := code.blocks
    simp only [BlockWrites.checked,Bool.and_eq_true,List.contains_iff_mem] at h
    rcases entry with rfl|rfl
    · exact h.1.1.1
    · exact h.1.1.2
  have blank : pre a false = {} := by rcases entry with rfl|rfl <;> rfl
  have start : Fits (pre a false) m s := by
    rw [blank]
    refine ⟨?_,trivial,?_,?_,slot⟩ <;> simp <;> omega
  have h := Index.project code.blocks code.index code.jump run mem false rfl start
  exact ⟨h.1,h.2.2.2.2.2⟩

private theorem call {r : ROM} (code : Code r bg hs pcs) (slot : Slot m)
    (ok : quiet (.call a) = true ∨ a = 0xdf4b ∨ a = 0xde05)
    (run : invoke r a m n) :
    effect r (BlockWrites.helper r) m n (.call a) ∧ Slot n := by
  simp only [invoke] at run
  simp only [effect]
  split at run
  · rename_i eq
    obtain ⟨s,rfl,test⟩ := run
    rw [ite_eq_left eq]
    refine ⟨⟨s,rfl,fun f => test (fun b => f (coord b))⟩,?_⟩
    have h := test (fun b => decide (Slot b))
    rw [code.wall] at h
    have valid : ∀ u, (u : RAM) 0x3ee = s.ram 0x3ee → decide (Slot u) = true :=
      fun _ same => decide_eq_true (by unfold Slot; rw [same]; exact slot)
    apply of_decide_eq_true
    rw [← h]
    simp only [choose]
    repeat' split
    all_goals exact valid _ rfl
  · rename_i ne
    rw [ite_eq_right ne]
    split at run
    · rename_i entry
      obtain ⟨s,t,h⟩ := run
      have result := block code slot entry h
      rcases entry with rfl|rfl <;> exact result
    · rename_i other
      have allowed := ok.resolve_right (by grind)
      simp only [quiet,List.contains_iff_mem,List.mem_cons] at allowed
      have checked := code.calls
      simp only [coverage,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at checked
      have mem := checked.1 a (allowed.resolve_left (by grind))
      have eq := Background.preserves_cell code.calls run mem 0x3ee rfl
      simp only [BlockWrites.helper,withHead,show a ≠ 0xde05 by grind,
        show a ≠ 0xbced by grind,↓reduceIte]
      exact ⟨run,by unfold Slot; rw [← eq]; exact slot⟩

private theorem ordinary {r : ROM} (code : Code r bg hs pcs) (slot : Slot m)
    (ok : quiet e = true) (run : action r m n e) :
    effect r (BlockWrites.helper r) m n e ∧ Slot n := by
  cases e with
  | pass => exact ⟨run,by change n = m at run; rw [run]; exact slot⟩
  | transfer => contradiction
  | call => exact call code slot (.inl ok) run
  | store a =>
    refine ⟨run,?_⟩
    obtain ⟨b,rfl⟩ := run
    simp [quiet] at ok
    unfold Slot at *
    simp [write]
    grind

/-- Before a head call all earlier events in this invocation are
ordinary. A wall correction or an external tail would end the path. -/
theorem beforeHead {r : ROM} (code : Code r bg hs pcs)
    (path : Path r 0xdc64 (es ++ (.call 0xbced :: tail)))
    (slot : Slot m) (run : Execution r es m n) : Slot n := by
  have ok := safe code.background path
  clear path
  induction run with
  | done => exact slot
  | step first _ ih =>
    simp only [List.cons_append] at ok
    generalize h : _ ++ (.call 0xbced :: tail) = rest at ok
    cases ok with
    | helper good more => subst rest; exact ih (ordinary code slot good first).2 more
    | _ => simp_all

theorem through {r : ROM} (code : Code r bg hs pcs)
    (path : Path r 0xdc64 es) (normal : OrdinaryOrCoin es)
    (slot : Slot m) (run : Execution r es m n) :
    Effects r (BlockWrites.helper r) es m n ∧ Slot n := by
  have ok := safe code.background path
  clear path
  induction ok generalizing m with
  | done => cases run; exact ⟨.done,slot⟩
  | helper good _ ih =>
    cases run with
    | step first rest =>
      obtain ⟨e,mid⟩ := ordinary code slot good first
      obtain ⟨more,last⟩ := ih (fun a ha => normal a (List.mem_cons_of_mem _ ha)) mid rest
      exact ⟨.step e more,last⟩
  | wall =>
    cases run with
    | step first rest =>
      cases rest
      obtain ⟨e,last⟩ := call code slot (.inr (.inl rfl)) first
      exact ⟨.step e .done,last⟩
  | exit =>
    cases run with
    | step first rest =>
      cases rest
      obtain ⟨e,last⟩ := call code slot (.inr (normal _ (by simp))) first
      exact ⟨.step e .done,last⟩

theorem cap {r : ROM} (movement : MotionCode r) (code : Code r bg hs pcs)
    (air : Bool) (s : CPU) (x : Byte) (buttons : Fin 4)
    (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (bounded : (velocity s.ram).bounded false)
    (table : ∃ mode fast intro turn, limits s.ram = NES.physics false mode fast intro turn)
    (left : 640 ≤ coord s.ram)
    {m n : RAM} (entry : ∀ test : Int → Int → Bool,
      motion r air s x (fun b _ => test (coord b) (NES.signedByte (velocity b).speed)) =
        test (coord m) (NES.signedByte (velocity m).speed))
    (path : Path r 0xdc64 es) (normal : OrdinaryOrCoin es)
    (slot : Slot m) (run : Execution r es m n) :
    coord n - coord s.ram ≤ 640 ∧ Slot n := by
  have h := through code path normal slot run
  exact ⟨BlockWrites.cap movement code.wall code.background code.calls code.blocks code.jump
    air s x buttons filtered bounded table left entry path normal h.1,h.2⟩

end Speedrun.Selector.Index

#print axioms Speedrun.Selector.Index.cap
