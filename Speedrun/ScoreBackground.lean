import Speedrun.ProbeTrace
import Speedrun.ScoreProof
import Speedrun.IndexPipe

namespace Speedrun.Selector.Score
open Background Index

def liveAt (p : Nat) : List Nat :=
  if p = 0xde05 then [7,0x753]
  else if p ≥ 0xde02 ∨ p < 0xdc64 then []
  else
    let ptr := between p 0xdcc4 0xdce4 || between p 0xdd01 0xdd1a ||
               between p 0xdd76 0xdd83 || p == 0xdd95 || between p 0xdd9c 0xddac
    [0x753] ++ (if p ≤ 0xdce4 then [0x398] else []) ++ (if ptr then [7] else [])

def At (p : Nat) (m : RAM) := ∀ i ∈ liveAt p, invariant i (m i)

def invoke (r : ROM) (a : Nat) (m n : RAM) : Prop :=
  if a = 0xdf4b then Index.invoke r a m n
  else if a = 0xbced ∨ a = 0xde05 then ∃ s t, Score.Run r a m s n t
  else Probe.Run r a m n

def action (r : ROM) (m n : RAM) : Event → Prop
  | .call a | .transfer a => Score.invoke r a m n
  | e => Index.action r m n e

inductive Execution (r : ROM) : List Event → RAM → RAM → Prop where
  | done : Execution r [] m m
  | step : action r m n e → Execution r es n z → Execution r (e::es) m z

def callOK (a : Nat) (before after : List Nat) : Bool :=
  if a = 0xdf4b then after.isEmpty
  else if a = 0xbced ∨ a = 0xde05 then
    subset (needs a) before && subset after (keeps a) && subset after before
  else helpers.contains a && after.all fun i =>
    (i == 7 && Probe.stage a == Probe.Stage.front) ||
      (before.contains i && ((i == 7 && Probe.stage a == Probe.Stage.ordinary) ||
        !quiet (.store i)))

def edge (p : Nat) (e : Event × Nat) :=
  let before := liveAt p
  let after := liveAt e.2
  match e.1 with
  | .pass => subset after before
  | .store a => subset after before && !after.contains (a % 2048)
  | .call a => callOK a before after
  | .transfer _ => false

def validBG (r : ROM) (p : Nat) :=
  match decode r p with
  | .ret => true
  | .unknown => false
  | .edges xs => xs.all (edge p)

structure Code (r : ROM) (bg hs pcs : List Nat) : Prop where
  index : Index.Code r bg hs pcs
  score : Score.checked r pcs = true
  buffer : Buffer.Code r
  probes : Probe.checked r hs = true
  paths : bg.all (validBG r) = true

private theorem call {r : ROM} (code : Score.Code r bg hs pcs)
    (ok : callOK a before after = true) (start : ∀ i ∈ before, invariant i (m i))
    (run : Score.invoke r a m n) :
    Index.invoke r a m n ∧ ∀ i ∈ after, invariant i (n i) := by
  simp only [callOK,Score.invoke] at ok run
  split at ok
  · rename_i wall
    rw [ite_eq_left wall] at run
    simp at ok
    subst after
    exact ⟨run,by simp⟩
  · rename_i notWall
    rw [ite_eq_right notWall] at run
    split at ok
    · rename_i special
      rw [ite_eq_left special] at run
      obtain ⟨s,t,trace⟩ := run
      simp only [Bool.and_eq_true] at ok
      have h := code.index.blocks
      simp only [BlockWrites.checked,Bool.and_eq_true,List.contains_iff_mem] at h
      have mem : a ∈ pcs := by
        rcases special with rfl|rfl
        · exact h.1.1.1
        · exact h.1.1.2
      have ind := code.index.index
      simp only [Index.checked,Bool.and_eq_true,beq_iff_eq] at ind
      have regs : Score.holds (mark a) s := by rcases special with rfl|rfl <;> trivial
      obtain ⟨block,stable⟩ := Score.project code.index.blocks code.score ind.1
        code.index.jump trace mem (fun i h => start i (member ok.1.1 h)) regs
      refine ⟨?_,?_⟩
      · simp only [Index.invoke,notWall,special,↓reduceIte]
        exact ⟨s,t,block⟩
      · intro i hi
        rw [← stable i (member ok.1.2 hi)]
        exact start i (member ok.2 hi)
    · rename_i other
      rw [ite_eq_right other] at run
      simp only [Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,Bool.or_eq_true,
        beq_iff_eq,Bool.not_eq_true'] at ok
      have cover := code.index.calls
      simp only [coverage,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at cover
      have mem := cover.1 _ ok.1
      obtain ⟨ret,high⟩ := Probe.project code.buffer code.index.calls code.probes run mem
      refine ⟨by simpa only [Index.invoke,notWall,other,↓reduceIte] using ret,?_⟩
      intro i hi
      rcases ok.2 _ hi with ⟨rfl,front⟩|⟨live,preserved⟩
      · rw [front] at high
        exact high
      have eq : m i = n i := by
        rcases preserved with ⟨rfl,plain⟩|safe
        · rw [plain] at high
          exact high
        exact Background.preserves_cell code.index.calls ret mem i safe
      rw [← eq]
      exact start _ live

private theorem transfer {r : ROM} (code : Score.Code r bg hs pcs)
    (ok : edge p (e,q) = true) (ready : At p m) (run : Score.action r m n e) :
    Index.action r m n e ∧ At q n := by
  cases e with
  | pass =>
    refine ⟨run,?_⟩
    change n = m at run
    subst n
    exact fun i hi => ready i (member ok hi)
  | store a =>
    refine ⟨run,?_⟩
    change ∃ b, n = write m (a % 2048) b at run
    obtain ⟨b,rfl⟩ := run
    simp [edge] at ok
    intro i hi
    have ne : i ≠ a % 2048 := by intro eq; subst i; exact ok.2 hi
    simpa [write,ne] using ready i (member ok.1 hi)
  | call => exact call code ok ready run
  | transfer => contradiction

theorem projectBG {r : ROM} (code : Score.Code r bg hs pcs)
    (path : Path r 0xdc64 es) (normal : BlockWrites.OrdinaryOrCoin es)
    (ready : At 0xdc64 m) (run : Score.Execution r es m n) :
    Index.Execution r es m n := by
  have flow := code.index.background
  simp only [certificate,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at flow
  suffices ∀ p xs, Path r p xs → (outside p = false → decode r p ≠ .ret → p ∈ bg) →
      BlockWrites.OrdinaryOrCoin xs → ∀ b, At p b → Score.Execution r xs b n →
      Index.Execution r xs b n from this _ _ path (fun _ _ => flow.1) normal _ ready run
  intro p xs tr
  induction tr with
  | @leave p _ =>
    intro _ allowed b entry trace
    cases trace with
    | step first rest =>
      cases rest
      have ok : callOK p (liveAt p) [] = true := by
        rcases allowed p (by simp) with rfl|rfl <;> decide
      exact .step (call code ok entry first).1 .done
  | done =>
    intro _ _ _ _ trace
    cases trace
    exact .done
  | @step p edges e q rest inside dec pair suffix ih =>
    intro mem allowed b entry trace
    cases trace with
    | step first more =>
      have ok := List.all_eq_true.mp code.paths _ (mem inside (by simp [dec]))
      have h := flow.2 _ (mem inside (by simp [dec]))
      simp only [validBG,Background.valid,dec,Bool.and_eq_true,List.all_eq_true] at ok h
      have next : outside q = false → decode r q ≠ .ret → q ∈ bg := by
        intro localPC notRet
        have good := h.2 _ pair
        simp [Background.validEdge,localPC] at good
        rcases good with ⟨_,dest⟩|⟨wall,ret⟩
        · exact dest
        · exact False.elim (notRet ret)
      obtain ⟨act,post⟩ := transfer code (ok _ pair) entry first
      exact .step act (ih next (fun a ha => allowed a (List.mem_cons_of_mem _ ha)) _ post more)

end Speedrun.Selector.Score
