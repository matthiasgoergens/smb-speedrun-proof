import Speedrun.StatusCode

namespace Speedrun.Selector.Graphics
open Background BlockWrites

def charge (p : Nat) :=
  if p = 0x863f then 10 else if p = 0x8f5b then 9 else 0

/-- Local contracts, still to be derived from register semantics.
Graphics stores use the actual index relative to the current queue.
A store that aliases the cursor must respect the same growth limit. -/
def contract (r : ROM) (p : Nat) (m : RAM) (s : Index.Reg) (a addr : Nat) (v : Byte) :=
  (match Score.mode r p with
    | .graphics hi =>
      let i := if r p = 0x99 then s.y.toNat else s.x.toNat
      addr = a + i ∧ i + 140 ≤ used m + hi
    | d => Score.Writes d m s a addr) ∧
  (addr = 0x300 → (Index.value r p s v).toNat ≤ used m + charge p)

def storeAt (r : ROM) (p : Nat) (m : RAM) (s : Index.Reg) (a addr : Nat) (v : Byte) :=
  match Status.kind (Status.rule p) with
  | .other => contract r p m s a addr v
  | .storeA => addr = a ∧ Index.value r p s v = s.a
  | .paint | .blank => addr = a + s.y.toNat
  | .data => addr = a + s.x.toNat
  | .scratch => addr = a
  | .cursor => addr = a ∧ Index.value r p s v = s.x

abbrev Run (r : ROM) := Score.Trace r (Status.step r) (storeAt r)

private theorem recover (ok : Status.validStore r p a = true)
    (h : Status.holds (Status.tag p) m s) (atAddr : storeAt r p m s a addr v) :
    contract r p m s a addr v ∧
    (Status.rule p ≠ .skip → Status.rule p ≠ .cursor → Status.rule p ≠ .storeA →
      write m addr (Index.value r p s v) 0x300 = m 0x300) := by
  cases k : Status.kind (Status.rule p) with
  | other =>
    have eq : Status.rule p = .skip := by
      cases e : Status.rule p <;> simp [e,Status.kind] at k ⊢
    exact ⟨by simpa only [storeAt,k] using atAddr,fun ne => False.elim (ne eq)⟩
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
    change s.a.toNat ≤ used m + 10 at h
    change addr = 0x300 ∧ Index.value r 0x863f s v = s.a at atAddr
    exact ⟨by simp [contract,mode,Score.Writes,atAddr.1,atAddr.2,charge,h],
      fun _ _ ne => False.elim (ne rfl)⟩
  | blank =>
    cases mode : Score.mode r p <;>
      simp [Status.validStore,k,mode] at ok
    obtain ⟨⟨⟨rfl,rfl⟩,op⟩,rfl⟩ := ok
    change s.y.toNat ≤ used m ∧ s.y.toNat ≠ 5 at h
    change addr = 0x2fb + s.y.toNat at atAddr
    simp [contract,mode,op,atAddr,write] <;> omega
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
    change s.x.toNat ≤ used m + 9 at h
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
  Status.post p == Status.post q && match e.1 with
  | .pass => Status.link p q && cost q ≤ cost p
  | .store a =>
    let good := match Score.mode r p with
      | .graphics _ => r p == 0x99 || r p == 0x9d
      | _ => true
    good && Status.link p q && Status.validStore r p a && charge p + cost q ≤ cost p
  | .call a => Status.accepts (Status.tag a) (Status.tag p) &&
    Status.accepts (Status.tag q) (Status.post a) && cost a + cost q ≤ cost p
  | .transfer _ => false

def valid (r : ROM) (p : Nat) :=
  match instruction r p with
  | .ret => Status.accepts (Status.post p) (Status.tag p)
  | .edges xs => Status.shape r p && xs.all (edgeOK r p)
  | .unknown => p == 0x8e16 && Head.destinations.all (fun q => Status.tag q == Status.Tag.none && cost q ≤ cost p)

private theorem writeBound (h : contract r p m s a addr v) (limit : used m ≤ 140) :
    Score.Writes (Score.mode r p) m s a addr ∧
    used (write m addr (Index.value r p s v)) ≤ used m + charge p := by
  obtain ⟨atAddr,growth⟩ := h
  constructor
  · cases mode : Score.mode r p <;> rw [mode] at atAddr <;> try exact atAddr
    simp only [Score.Writes] at *
    omega
  · unfold used at *
    by_cases eq : addr = 0x300
    · specialize growth eq
      simp [write,eq]
      omega
    · simp [write,Ne.symm eq]

theorem project {r : ROM} {pcs : List Nat}
    (flow : BlockWrites.checked r pcs = true)
    (tab : Status.table r = true) (proof : pcs.all (valid r) = true) (indirect : instruction r 0x8e16 = .unknown)
    (jump : Head.SafeDispatch r) (run : Run r p m s n t) (mem : p ∈ pcs)
    (regs : Status.holds (Status.tag p) m s) (room : used m + cost p ≤ 140) :
    Score.Run r p m s n t ∧ used n ≤ used m + cost p ∧ Status.holds (Status.post p) n t := by
  simp only [BlockWrites.checked,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at flow
  simp only [List.all_eq_true] at proof
  have successor {i xs e q} (member : i ∈ pcs)
      (dec : instruction r i = .edges xs) (edge : (e,q) ∈ xs) :
      q ∈ pcs ∧ edgeOK r i (e,q) = true ∧
        (∀ a, e = .call a → a ∈ pcs) := by
    have good := flow.2 i member
    have ok := proof i member
    simp only [BlockWrites.valid,valid,dec,Bool.and_eq_true,List.all_eq_true] at good ok
    have h := good _ edge
    simp only [BlockWrites.validEdge,Bool.and_eq_true,List.contains_iff_mem] at h
    refine ⟨h.1,ok.2 _ edge,?_⟩
    intro a eq
    subst e
    exact List.contains_iff_mem.mp h.2
  induction run with
  | done d =>
    have ok := proof _ mem
    simp only [valid,d] at ok
    exact ⟨.done d,Nat.le_add_right _ _,Status.accept ok regs⟩
  | pass d edge guard upd eff _ ih =>
    obtain ⟨dest,ok,_⟩ := successor mem d edge
    simp only [edgeOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨post,ok⟩ := ok
    have next := Status.next (by omega) tab ok.1 regs (fun _ _ _ => rfl) eff
    obtain ⟨tail,bound,last⟩ := ih dest next (by omega)
    exact ⟨.pass d edge guard upd trivial tail,by omega,by rw [post]; exact last⟩
  | store d edge atAddr upd eff _ ih =>
    obtain ⟨dest,ok,_⟩ := successor mem d edge
    simp only [edgeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨post,ok⟩ := ok
    have post := beq_iff_eq.mp post
    obtain ⟨localBound,stable⟩ := recover ok.1.2 regs atAddr
    have next := Status.next (by omega) tab ok.1.1.2 regs stable eff
    obtain ⟨index,growth⟩ := writeBound localBound (by omega)
    obtain ⟨tail,bound,last⟩ := ih dest next (by omega)
    exact ⟨.store d edge index upd trivial tail,by omega,by rw [post]; exact last⟩
  | call d edge _ _ callee caller =>
    obtain ⟨dest,ok,target⟩ := successor mem d edge
    simp only [edgeOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨post,ok⟩ := ok
    obtain ⟨sub,growth,out⟩ := callee (target _ rfl) (Status.accept ok.1.1 regs) (by omega)
    obtain ⟨tail,bound,last⟩ := caller dest (Status.accept ok.1.2 out) (by omega)
    exact ⟨.call d edge sub tail,by omega,by rw [post]; exact last⟩
  | jump arrive _ ih =>
    have ok := proof _ mem
    simp only [valid,indirect,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
    have dest := Head.destination jump arrive
    obtain ⟨blank,price⟩ := ok.2 _ dest
    obtain ⟨tail,bound,last⟩ := ih (flow.1.2 _ dest) (by rw [blank]; trivial) (by omega)
    exact ⟨.jump arrive tail,by omega,trivial⟩

end Speedrun.Selector.Graphics

#print axioms Speedrun.Selector.Graphics.project
