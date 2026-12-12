import Speedrun.Graphics
import Speedrun.ScorePipe

namespace Speedrun.Selector.Graphics
open Background BlockWrites

def price : Event → Nat
  | .call a | .transfer a => if a = 0xbced ∨ a = 0xde05 then cost a else 0
  | _ => 0

def total (es : List Event) := (es.map price).sum

def remaining (p : Nat) := if p ≤ 0xdce4 then 64 else 18

def validBG (r : ROM) (p : Nat) :=
  match decode r p with
  | .ret => true
  | .unknown => false
  | .edges xs => xs.all fun e => price e.1 + remaining e.2 ≤ remaining p

structure Code (r : ROM) (bg hs pcs : List Nat) : Prop extends Score.Code r bg hs pcs where
  widths : Status.table r = true
  draws : pcs.all (valid r) = true
  budget : bg.all (validBG r) = true

theorem budget {r : ROM} (code : Code r bg hs pcs)
    (path : Path r 0xdc64 es) (normal : OrdinaryOrCoin es) : total es ≤ 64 := by
  have flow := code.index.background
  simp only [certificate,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at flow
  suffices ∀ p xs, Path r p xs → (outside p = false → decode r p ≠ .ret → p ∈ bg) →
      OrdinaryOrCoin xs → total xs ≤ remaining p from this _ _ path (fun _ _ => flow.1) normal
  intro p xs tr
  induction tr with
  | @leave p _ =>
    intro _ allowed
    rcases allowed p (by simp) with rfl|rfl <;> decide
  | done => exact fun _ _ => Nat.zero_le _
  | @step p edges e q rest inside dec pair suffix ih =>
    intro mem allowed
    have ok := List.all_eq_true.mp code.budget _ (mem inside (by simp [dec]))
    have h := flow.2 _ (mem inside (by simp [dec]))
    simp only [validBG,Background.valid,dec,Bool.and_eq_true,List.all_eq_true,
      decide_eq_true_eq] at ok h
    have next : outside q = false → decode r q ≠ .ret → q ∈ bg := by
      intro localPC notRet
      have good := h.2 _ pair
      simp [Background.validEdge,localPC] at good
      rcases good with ⟨_,dest⟩|⟨wall,ret⟩
      · exact dest
      · exact False.elim (notRet ret)
    have bound := ih next (fun a ha => allowed a (List.mem_cons_of_mem _ ha))
    simpa [total] using Nat.le_trans (Nat.add_le_add_left bound (price e)) (ok _ pair)

def action (r : ROM) (m n : RAM) (e : Event) : Prop :=
  match e with
  | .call 0xbced => ∃ s t, Run r 0xbced m s n t
  | .transfer 0xde05 => ∃ s t, Run r 0xde05 m s n t
  | _ => Score.action r m n e

inductive Execution (r : ROM) : List Event → RAM → RAM → Prop where
  | done : Execution r [] m m
  | step : action r m n e → Execution r es n z → Execution r (e::es) m z

private theorem block {r : ROM} (code : Code r bg hs pcs)
    (entry : a = 0xbced ∨ a = 0xde05)
    (ready : Score.Ready a m) (run : ∃ s t, Run r a m s n t) (room : (m 0x300).toNat + cost a ≤ 140) :
    Score.invoke r a m n ∧ (n 0x300).toNat ≤ (m 0x300).toNat + cost a := by
  have h := code.index.blocks
  simp only [BlockWrites.checked,Bool.and_eq_true,List.contains_iff_mem] at h
  have mem : a ∈ pcs := by
    rcases entry with rfl|rfl
    · exact h.1.1.1
    · exact h.1.1.2
  have ind := code.index.index
  simp only [Index.checked,Bool.and_eq_true,beq_iff_eq] at ind
  obtain ⟨s,t,tr⟩ := run
  have initial : Status.holds false (Status.tag a) m s := by
    rcases entry with rfl|rfl <;> trivial
  have marks : Score.holds (Score.mark a) s := by rcases entry with rfl|rfl <;> trivial
  have perm : Status.permitted a false = true := by rcases entry with rfl|rfl <;> decide
  obtain ⟨sub,growth,_⟩ := project code.index.blocks code.score code.widths code.draws ind.1
    code.index.jump tr mem ready marks perm initial room
  refine ⟨?_,growth⟩
  rcases entry with rfl|rfl <;> exact ⟨s,t,sub⟩

private theorem ordinary {r : ROM} (code : Code r bg hs pcs)
    (edge : Score.edge p (e,q) = true) (start : Score.At p m)
    (ok : quiet e = true) (run : action r m n e) (room : (m 0x300).toNat + price e ≤ 140) :
    Score.action r m n e ∧ (n 0x300).toNat ≤ (m 0x300).toNat + price e := by
  cases e with
  | pass =>
    change n = m at run
    exact ⟨run,by rw [run]; exact Nat.le_add_right _ _⟩
  | transfer => contradiction
  | store a =>
    refine ⟨run,?_⟩
    change ∃ b, n = write m (a % 2048) b at run
    obtain ⟨b,rfl⟩ := run
    simp [quiet] at ok
    have ne : 0x300 ≠ a % 2048 := by grind
    simp [write,ne,price]
  | call a =>
    by_cases head : a = 0xbced
    · subst a
      simp [Score.edge,Score.callOK] at edge
      exact block code (.inl rfl) (fun i hi => start i (Score.member edge.1.1 hi)) run room
    simp [action,head] at run
    refine ⟨run,?_⟩
    simp [quiet,head] at ok
    have other : a ≠ 0xdf4b ∧ a ≠ 0xde05 := by
      simp [helpers] at ok
      omega
    simp [Score.action,Score.invoke,head,other.1,other.2] at run
    have cover := code.index.calls
    simp only [coverage,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at cover
    have mem := cover.1 _ ok
    have ret := (Probe.project code.buffer code.index.calls code.probes run mem).1
    have eq := preserves_cell code.index.calls ret mem 0x300 rfl
    rw [← eq]
    exact Nat.le_add_right _ _

theorem through {r : ROM} (code : Code r bg hs pcs)
    (path : Path r 0xdc64 es) (normal : OrdinaryOrCoin es)
    (entry : Score.At 0xdc64 m) (cursor : (m 0x300).toNat ≤ 76) (run : Execution r es m n) :
    Score.Execution r es m n := by
  have room : (m 0x300).toNat + total es ≤ 140 := by
    have := budget code path normal
    omega
  have flow := code.index.background
  simp only [certificate,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at flow
  suffices ∀ p xs, Path r p xs → (outside p = false → decode r p ≠ .ret → p ∈ bg) →
      OrdinaryOrCoin xs → Safe xs → ∀ b, Score.At p b → (b 0x300).toNat + total xs ≤ 140 →
      Execution r xs b n → Score.Execution r xs b n from
    this _ _ path (fun _ _ => flow.1) normal (safe code.index.background path) _ entry room run
  intro p xs tr
  induction tr with
  | @leave p _ =>
    intro _ allowed _ b start limit trace
    cases trace with
    | step first rest =>
      cases rest
      rcases allowed p (by simp) with rfl|rfl
      · exact .step first .done
      · have ready : Score.Ready 0xde05 b := fun i hi =>
          start i (Score.member (show Score.subset (Score.needs 0xde05)
            (Score.liveAt 0xde05) = true by decide) hi)
        exact .step (block code (.inr rfl) ready first (by simpa [total,price] using limit)).1 .done
  | done =>
    intro _ _ _ _ _ _ trace
    cases trace
    exact .done
  | @step p edges e q rest inside dec pair suffix ih =>
    intro mem allowed safePath b start limit trace
    cases trace with
    | step first more =>
      have ok := List.all_eq_true.mp code.paths _ (mem inside (by simp [dec]))
      have h := flow.2 _ (mem inside (by simp [dec]))
      simp only [Score.validBG,Background.valid,dec,Bool.and_eq_true,List.all_eq_true] at ok h
      have next : outside q = false → decode r q ≠ .ret → q ∈ bg := by
        intro localPC notRet
        have good := h.2 _ pair
        simp [Background.validEdge,localPC] at good
        rcases good with ⟨_,dest⟩|⟨wall,ret⟩
        · exact dest
        · exact False.elim (notRet ret)
      cases safePath with
      | helper good tail =>
        simp only [total,List.map_cons,List.sum_cons] at limit
        obtain ⟨act,growth⟩ := ordinary code (ok _ pair) start good first (by omega)
        have post := (Score.transfer code.toCode (ok _ pair) start act).2
        exact .step act (ih next (fun a ha => allowed a (List.mem_cons_of_mem _ ha))
          tail _ post (by unfold total; omega) more)
      | wall =>
        cases more
        exact .step first .done
      | exit =>
        have bad := ok _ pair
        contradiction

structure Tick (r : ROM) (m n : RAM) extends Index.TickData r m n where
  player : (before 0x753).toNat ≤ 1
  vine : (before 0x398).toNat ≤ 83
  cursor : (before 0x300).toNat ≤ 76
  collision : Execution r events before after

structure Opening (r : ROM) (n : Nat) extends Index.OpeningData r n where
  calls : ∀ k < n, Tick r (ram k) (ram (k+1))

open NES World11

theorem pipe {r : ROM} (setup : Setup.Code r) (movement : MotionCode r)
    (code : Code r bg hs pcs) (o : Opening r n)
    (arrived : atBonusPipe (coord (o.ram n)).toNat) : 368 ≤ n := by
  refine Score.pipe setup movement code.toCode ⟨o.toOpeningData,fun k h => ?_⟩ arrived
  let t := o.calls k h
  exact ⟨t.toTickData,t.player,t.vine,through code t.path t.normal (by
    intro i mem
    change i ∈ [0x753,0x398] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact t.player
    · exact t.vine) t.cursor t.collision⟩

end Speedrun.Selector.Graphics

#print axioms Speedrun.Selector.Graphics.pipe
