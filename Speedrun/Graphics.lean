import Speedrun.ScoreTrace

namespace Speedrun.Selector.Graphics
open Background BlockWrites

/-- Credit for a fixed draw at offset $41 even with an empty queue. -/
def used (m : RAM) := max 65 (m 0x300).toNat

def charge (p : Nat) :=
  if p = 0x863f then 10 else if p = 0x8f5b then 9 else 0

/-- Local contracts, still to be derived from register semantics.
Graphics stores use the actual index relative to the current queue.
A store that aliases the cursor must respect the same growth limit. -/
def storeAt (r : ROM) (p : Nat) (m : RAM) (s : Index.Reg) (a addr : Nat) (v : Byte) :=
  (match Score.mode r p with
    | .graphics hi =>
      let i := if r p = 0x99 then s.y.toNat else s.x.toNat
      addr = a + i ∧ i + 140 ≤ used m + hi
    | d => Score.Writes d m s a addr) ∧
  (addr = 0x300 → (Index.value r p s v).toNat ≤ used m + charge p)

abbrev Run (r : ROM) := Score.Trace r Score.forget (storeAt r)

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
  match e.1 with
  | .pass => cost q ≤ cost p
  | .store _ =>
    let good := match Score.mode r p with
      | .graphics _ => r p == 0x99 || r p == 0x9d
      | _ => true
    good && charge p + cost q ≤ cost p
  | .call a => cost a + cost q ≤ cost p
  | .transfer _ => false

def valid (r : ROM) (p : Nat) :=
  match instruction r p with
  | .ret => true
  | .edges xs => xs.all (edgeOK r p)
  | .unknown => p == 0x8e16 && Head.destinations.all (fun q => cost q ≤ cost p)

private theorem writeBound (h : storeAt r p m s a addr v) (limit : used m ≤ 140) :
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
    (proof : pcs.all (valid r) = true) (indirect : instruction r 0x8e16 = .unknown)
    (jump : Head.SafeDispatch r) (run : Run r p m s n t) (mem : p ∈ pcs)
    (room : used m + cost p ≤ 140) :
    Score.Run r p m s n t ∧ used n ≤ used m + cost p := by
  simp only [BlockWrites.checked,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at flow
  simp only [List.all_eq_true] at proof
  have successor {i xs e q} (member : i ∈ pcs)
      (dec : instruction r i = .edges xs) (edge : (e,q) ∈ xs) :
      q ∈ pcs ∧ edgeOK r i (e,q) = true ∧
        (∀ a, e = .call a → a ∈ pcs) := by
    have good := flow.2 i member
    have ok := proof i member
    simp only [BlockWrites.valid,valid,dec,List.all_eq_true] at good ok
    have h := good _ edge
    simp only [BlockWrites.validEdge,Bool.and_eq_true,List.contains_iff_mem] at h
    refine ⟨h.1,ok _ edge,?_⟩
    intro a eq
    subst e
    exact List.contains_iff_mem.mp h.2
  induction run with
  | done d => exact ⟨.done d,Nat.le_add_right _ _⟩
  | pass d edge guard upd _ _ ih =>
    obtain ⟨dest,ok,_⟩ := successor mem d edge
    simp [edgeOK] at ok
    obtain ⟨tail,bound⟩ := ih dest (by omega)
    exact ⟨.pass d edge guard upd trivial tail,by omega⟩
  | store d edge atAddr upd _ _ ih =>
    obtain ⟨dest,ok,_⟩ := successor mem d edge
    simp only [edgeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨index,growth⟩ := writeBound atAddr (by omega)
    obtain ⟨tail,bound⟩ := ih dest (by omega)
    exact ⟨.store d edge index upd trivial tail,by omega⟩
  | call d edge _ _ callee caller =>
    obtain ⟨dest,ok,target⟩ := successor mem d edge
    simp [edgeOK] at ok
    obtain ⟨sub,growth⟩ := callee (target _ rfl) (by omega)
    obtain ⟨tail,bound⟩ := caller dest (by omega)
    exact ⟨.call d edge sub tail,by omega⟩
  | jump arrive _ ih =>
    have ok := proof _ mem
    simp only [valid,indirect,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    have dest := Head.destination jump arrive
    have := ok.2 _ dest
    obtain ⟨tail,bound⟩ := ih (flow.1.2 _ dest) (by omega)
    exact ⟨.jump arrive tail,by omega⟩

end Speedrun.Selector.Graphics

#print axioms Speedrun.Selector.Graphics.project
