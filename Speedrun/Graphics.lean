import Speedrun.StatusCode
import Speedrun.ScoreProof

namespace Speedrun.Selector.Graphics
open Background BlockWrites

def charge (p : Nat) :=
  if p = 0x863f then 10 else if p = 0x8f5b then 9 else 0

/-- Local bounds derived from register semantics and live RAM.
Graphics stores use the actual index relative to the current queue.
A store that aliases the cursor must respect the same growth limit. -/
def contract (r : ROM) (p : Nat) (m : RAM) (s : Index.Reg) (a addr : Nat) (v : Byte) :=
  (match Score.mode r p with
    | .graphics hi =>
      let i := if r p = 0x99 then s.y.toNat else s.x.toNat
      addr = a + i ∧ i + 140 ≤ used m + hi
    | d => Score.Writes d m s a addr) ∧
  (addr = 0x300 → (Index.value r p s v).toNat ≤ (m 0x300).toNat + charge p)

def storeAt (r : ROM) (p : Nat) (m : RAM) (s : Index.Reg) (a addr : Nat) (v : Byte) :=
  match Status.kind (Status.rule p) with
  | .other => Score.Writes (Score.mode r p) m s a addr
  | .storeA => addr = a ∧ Index.value r p s v = s.a
  | .paint | .blank => addr = a + s.y.toNat
  | .data => addr = a + s.x.toNat
  | .scratch => addr = a
  | .cursor => addr = a ∧ Index.value r p s v = s.x

abbrev Run (r : ROM) := Score.Trace r (Status.step r) (storeAt r)

private theorem recover (ok : Status.validStore r p a = true)
    (cert : Score.certified (Score.mode r p) (Index.source r p) p a = true)
    (ready : Score.Ready p m) (marks : Score.holds (Score.mark p) s)
    (h : Status.holds fixed (Status.tag p) m s) (atAddr : storeAt r p m s a addr v) :
    contract r p m s a addr v ∧
    (Status.rule p ≠ .skip → Status.rule p ≠ .cursor → Status.rule p ≠ .storeA →
      write m addr (Index.value r p s v) 0x300 = m 0x300) := by
  cases k : Status.kind (Status.rule p) with
  | other =>
    have eq : Status.rule p = .skip := by
      cases e : Status.rule p <;> simp [e,Status.kind] at k ⊢
    simp only [storeAt,k] at atAddr
    obtain ⟨lo,hi,_⟩ := Score.offset cert ready marks atAddr
    refine ⟨?_,fun ne => False.elim (ne eq)⟩
    cases mode : Score.mode r p <;>
      simp only [Status.validStore,k,mode,Bool.or_eq_true,decide_eq_true_eq] at ok
    all_goals try contradiction
    all_goals
      rw [mode] at hi atAddr
      unfold contract
      rw [mode]
      exact ⟨atAddr,by omega⟩
  | paint =>
    have bound := Status.paintBound k h
    cases mode : Score.mode r p <;>
      simp [Status.validStore,k,mode] at ok
    simp [storeAt,k] at atAddr
    obtain ⟨⟨op,lo⟩,rfl⟩ := ok
    simp [contract,mode,op,write,atAddr] <;> omega
  | storeA =>
    cases mode : Score.mode r p <;>
      simp [Status.validStore,k,mode] at ok
    obtain ⟨rfl,rfl⟩ := ok
    change s.a.toNat ≤ (m 0x300).toNat + 10 at h
    change addr = 0x300 ∧ Index.value r 0x863f s v = s.a at atAddr
    exact ⟨by simp [contract,mode,Score.Writes,atAddr.1,atAddr.2,charge,h],
      fun _ _ ne => False.elim (ne rfl)⟩
  | blank =>
    cases mode : Score.mode r p <;>
      simp [Status.validStore,k,mode] at ok
    obtain ⟨⟨⟨rfl,rfl⟩,op⟩,rfl⟩ := ok
    change s.y.toNat ≤ (m 0x300).toNat ∧ s.y.toNat ≠ 5 at h
    change addr = 0x2fb + s.y.toNat at atAddr
    simp [contract,mode,op,atAddr,write,used] <;> omega
  | data =>
    have bound := Status.dataBound k h
    cases mode : Score.mode r p <;>
      simp [Status.validStore,k,mode] at ok
    simp [storeAt,k] at atAddr
    obtain ⟨⟨op,lo⟩,rfl⟩ := ok
    simp [contract,mode,op,write,atAddr] <;> omega
  | scratch =>
    cases mode : Score.mode r p <;>
      simp [Status.validStore,k,mode] at ok
    simp [storeAt,k] at atAddr
    subst addr
    simp [contract,mode,Score.Writes,write,Nat.ne_of_lt ok,Ne.symm (Nat.ne_of_lt ok)]
  | cursor =>
    cases mode : Score.mode r p <;>
      simp [Status.validStore,k,mode] at ok
    obtain ⟨rfl,rfl⟩ := ok
    change s.x.toNat ≤ (m 0x300).toNat + 9 at h
    change addr = 0x300 ∧ Index.value r 0x8f5b s v = s.x at atAddr
    exact ⟨by simp [contract,mode,Score.Writes,atAddr.1,atAddr.2,charge,h],
      fun _ ne => False.elim (ne rfl)⟩

/-- Upper potential on the sum of remaining charges up to return.
Checked at every branch, including both outcomes of the digit loop. -/
def cost (p : Nat) : Nat :=
  if p == 0x863f || Index.between p 0x8a6b 0x8a94 then 10
  else if Index.between p 0x8f0b 0x8f5b then 9
  else if Index.between p 0xbced 0xbcfc then 46
  else if Index.between p 0xbcff 0xbd72 || p == 0xbd78 || p == 0xbd9b || p == 0xbe02 then 36
  else if Index.between p 0x8e04 0x8f08 || Index.between p 0xbb38 0xbb7d ||
          Index.between p 0xbbfe 0xbc36 || Index.between p 0xbd9e 0xbdbd ||
          Index.between p 0xbe05 0xbe18 || Index.between p 0xbe1f 0xbe3d ||
          Index.between p 0xde05 0xde0b then 18
  else 0

def edgeOK (r : ROM) (p : Nat) (e : Event × Nat) : Bool :=
  let q := e.2
  Status.modes (Status.control p q) && Status.post p == Status.post q && match e.1 with
  | .pass => Status.link p q && cost q ≤ cost p
  | .store a =>
    let good := match Score.mode r p with
      | .graphics _ => r p == 0x99 || r p == 0x9d
      | _ => true
    good && Status.link p q && Status.validStore r p a && charge p + cost q ≤ cost p
  | .call a => Status.modes (Status.enter p a q) && Status.accepts (Status.tag a) (Status.tag p) &&
    Status.accepts (Status.tag q) (Status.post a) && cost a + cost q ≤ cost p
  | .transfer _ => false

def valid (r : ROM) (p : Nat) :=
  match instruction r p with
  | .ret => Status.accepts (Status.post p) (Status.tag p)
  | .edges xs => Status.shape r p && xs.all (edgeOK r p)
  | .unknown => p == 0x8e16 && Head.destinations.all (fun q => Status.permitted q false && Status.tag q == Status.Tag.none && cost q ≤ cost p)

private theorem writeBound (h : contract r p m s a addr v) (limit : used m ≤ 140) :
    Score.Writes (Score.mode r p) m s a addr ∧
    (write m addr (Index.value r p s v) 0x300).toNat ≤ (m 0x300).toNat + charge p := by
  obtain ⟨atAddr,growth⟩ := h
  constructor
  · cases mode : Score.mode r p <;> rw [mode] at atAddr <;> try exact atAddr
    simp only [Score.Writes] at *
    omega
  · by_cases eq : addr = 0x300
    · specialize growth eq
      simp [write,eq,growth]
    · simp [write,Ne.symm eq]

theorem project {r : ROM} {pcs : List Nat}
    (flow : BlockWrites.checked r pcs = true)
    (sc : Score.checked r pcs = true)
    (tab : Status.table r = true) (proof : pcs.all (valid r) = true) (indirect : instruction r 0x8e16 = .unknown)
    (jump : Head.SafeDispatch r) (run : Run r p m s n t) (mem : p ∈ pcs)
    (ready : Score.Ready p m) (marks : Score.holds (Score.mark p) s)
    {fixed : Bool} (perm : Status.permitted p fixed = true)
    (regs : Status.holds fixed (Status.tag p) m s) (room : (m 0x300).toNat + cost p ≤ 140) :
    Score.Run r p m s n t ∧ (n 0x300).toNat ≤ (m 0x300).toNat + cost p ∧ Status.holds fixed (Status.post p) n t := by
  have blocks := flow
  have checked := sc
  simp only [Score.checked,List.all_eq_true] at sc
  simp only [BlockWrites.checked,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at flow
  simp only [List.all_eq_true] at proof
  have successor {i xs e q} (member : i ∈ pcs)
      (dec : instruction r i = .edges xs) (edge : (e,q) ∈ xs) :
      q ∈ pcs ∧ edgeOK r i (e,q) = true ∧ Score.edgeOK r i (e,q) = true ∧
        (∀ a, e = .call a → a ∈ pcs) := by
    have good := flow.2 i member
    have ok := proof i member
    have score := sc i member
    simp only [Score.valid,dec,List.all_eq_true] at score
    simp only [BlockWrites.valid,valid,dec,Bool.and_eq_true,List.all_eq_true] at good ok
    have h := good _ edge
    simp only [BlockWrites.validEdge,Bool.and_eq_true,List.contains_iff_mem] at h
    refine ⟨h.1,ok.2 _ edge,score _ edge,?_⟩
    intro a eq
    subst e
    exact List.contains_iff_mem.mp h.2
  have transfer {p q : Nat} {f : Bool} (ok : Status.modes (Status.control p q) = true)
      (perm : Status.permitted p f = true) : Status.permitted q f = true := by
    have h := Status.modeAt ok f
    simp [Status.control,perm] at h
    exact h.1.1
  induction run generalizing fixed with
  | done d =>
    have ok := proof _ mem
    simp only [valid,d] at ok
    exact ⟨.done d,Nat.le_add_right _ _,Status.accept ok regs⟩
  | pass d edge guard upd eff _ ih =>
    obtain ⟨dest,ok,score,_⟩ := successor mem d edge
    simp only [edgeOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨modes,post⟩,ok⟩ := ok
    obtain ⟨conn,update⟩ := Score.update score ready marks upd
    obtain ⟨live,after⟩ := Score.forward conn ready update (fun _ _ => rfl)
    have next := Status.next (Status.modeAt modes _) perm (by unfold used; omega) tab ok.1 regs (fun _ _ _ => rfl) eff
    obtain ⟨tail,bound,last⟩ := ih dest live after (transfer modes perm) next (by omega)
    exact ⟨.pass d edge guard upd trivial tail,by omega,by rw [post]; exact last⟩
  | @store p xs q m s a addr v free _ _ d edge atAddr upd eff _ ih =>
    obtain ⟨dest,ok,score,_⟩ := successor mem d edge
    simp only [edgeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨modes,post⟩,ok⟩ := ok
    have post := beq_iff_eq.mp post
    simp only [Score.edgeOK,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at score
    obtain ⟨conn,update⟩ := Score.update score.1.1 ready marks upd
    obtain ⟨localBound,stable⟩ := recover ok.1.2 score.1.2 ready marks regs atAddr
    have next := Status.next (Status.modeAt modes _) perm (by unfold used; omega) tab ok.1.1.2 regs stable eff
    obtain ⟨index,growth⟩ := writeBound localBound (by unfold used; omega)
    obtain ⟨lo,hi,_⟩ := Score.offset score.1.2 ready marks index
    have same : ∀ i ∈ Score.live p q, m i = write m addr (Index.value r p s v) i := by
      intro i mem
      have := score.2 i mem
      simp [write,show i ≠ addr by omega]
    obtain ⟨live,after⟩ := Score.forward conn ready update same
    obtain ⟨tail,bound,last⟩ := ih dest live after (transfer modes perm) next (by omega)
    exact ⟨.store d edge index upd trivial tail,by omega,by rw [post]; exact last⟩
  | call d edge _ _ callee caller =>
    obtain ⟨dest,ok,score,target⟩ := successor mem d edge
    simp only [edgeOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨modes,post⟩,ok⟩ := ok
    simp only [Score.edgeOK,Bool.and_eq_true] at score
    obtain ⟨start,entry⟩ := Score.forward score.1.2 ready marks (fun _ _ => rfl)
    have valid := Status.modeAt ok.1.1.1 fixed
    simp only [Status.enter,perm,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,beq_iff_eq] at valid
    have subRegs := Status.accept ok.1.1.2 regs
    obtain ⟨sub,growth,out⟩ := callee (target _ rfl) start entry valid.1 (by
      rcases valid.2 with eq|empty
      · rw [eq]; exact subRegs
      · rw [empty.1]; trivial) (by omega)
    have keep := (Score.project blocks checked indirect jump sub (target _ rfl) start entry).2
    obtain ⟨live,after⟩ := Score.forward score.1.1 ready (by trivial)
      (fun i hi => keep i (Score.member score.2 hi))
    obtain ⟨tail,bound,last⟩ := caller dest live after (transfer modes perm) (by
      rcases valid.2 with eq|empty
      · rw [eq] at out; exact Status.accept ok.1.2 out
      · rw [empty.2]; trivial) (by omega)
    exact ⟨.call d edge sub tail,by omega,by rw [post]; exact last⟩
  | jump arrive _ ih =>
    have ok := proof _ mem
    simp only [valid,indirect,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
    have dest := Head.destination jump arrive
    obtain ⟨⟨permitted,blank⟩,price⟩ := ok.2 _ dest
    have score := sc _ mem
    simp only [Score.valid,indirect,Bool.and_eq_true,List.all_eq_true] at score
    obtain ⟨live,after⟩ := Score.forward (score.2 _ dest) ready marks (fun _ _ => rfl)
    obtain ⟨tail,bound,last⟩ := ih (flow.1.2 _ dest) live after permitted (by rw [blank]; trivial) (by omega)
    exact ⟨.jump arrive tail,by omega,trivial⟩

end Speedrun.Selector.Graphics

#print axioms Speedrun.Selector.Graphics.project
