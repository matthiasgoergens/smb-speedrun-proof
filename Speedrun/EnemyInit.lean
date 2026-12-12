import Speedrun.Background

namespace Speedrun.Warps.EnemyInit
open Selector Selector.Background

/-- Ordinary IDs present in the warp rooms, plus the trigger.
Allow any of these at every dispatch, including group members. -/
def ids : List Nat := [0,2,3,6,0x26,0x27,0x34]

def target (r : ROM) (id : Nat) :=
  r (0xc282+2*id) + 256*r (0xc283+2*id)

/-- Stop at the cursor-update suffixes. JumpEngine consumes the
return address of the call at $C27F. Model the table selection as
a tail jump and omit the scratch writes to $04 through $07. -/
def instruction (r : ROM) (p : Nat) : Flow :=
  let b := r (p+1)
  let a := b + 256*r (p+2)
  if p = 0xc211 ∨ p = 0xc784 then .ret
  else if p = 0xc27f then
    if r p == 0x20 && a == 0x8e04 then
      .edges (ids.map fun id => (.pass,target r id))
    else .unknown
  else match r p with
  | 0x95 => if b+5 < 256 then .edges [(.store b,p+2)] else .unknown
  | 0x9d | 0xce => .edges [(.store a,p+3)]
  | 0xe0 => .edges [(.pass,p+2)]
  | _ => decode r p

def width (r : ROM) (p : Nat) :=
  if r p == 0x95 || r p == 0x9d then 5 else 0

def fields : List Nat := [1,8,0xe7,0xe8,0xe9,0xea,0x6cb,0x6cd,0x6d6,0x723,0x739,0x73b,0x745,0x75f]

def group (p : Nat) : Bool := 0xc732 ≤ p && p ≤ 0xc784

def follows (p q : Nat) := !group q || group p

def valid (r : ROM) (pcs : List Nat) (p : Nat) : Bool :=
  match instruction r p with
  | .ret => true
  | .unknown => false
  | .edges xs => xs.all fun (e,q) => (pcs.contains q && follows p q) && match e with
    | .pass => true
    | .call a => pcs.contains a && !group a
    | .store a => ((a + width r p < 2048 &&
        (a + width r p < 22 || 27 < a || p == 0xc208 || p == 0xc75d)) &&
        (a + width r p < 15 || 20 < a || (a == 15 && (p == 0xc20c || p == 0xc77a)))) &&
        fields.all (fun i => i < a || a + width r p < i)
    | .transfer _ => false

/-- A closed set of instruction addresses, including paths
through both sides of each branch and all group iterations. -/
def pcs := [
  0xc208,0xc20a,0xc20c,0xc20e,0xc211,0xc226,0xc228,0xc22a,
  0xc22d,0xc26c,0xc26e,0xc270,0xc272,0xc273,0xc275,0xc277,
  0xc279,0xc27b,0xc27e,0xc27f,0xc2f0,0xc2f1,0xc2f4,0xc30e,
  0xc310,0xc313,0xc315,0xc316,0xc319,0xc31b,0xc31e,0xc321,
  0xc323,0xc325,0xc346,0xc348,0xc34a,0xc34c,0xc34e,0xc351,
  0xc353,0xc355,0xc356,0xc358,0xc35a,0xc35c,0xc35f,0xc361,
  0xc363,0xc365,0xc367,0xc36a,
  0xc732,0xc734,0xc736,0xc738,0xc73a,0xc73c,0xc73f,
  0xc741,0xc744,0xc746,0xc748,0xc749,0xc74a,0xc74c,0xc74d,
  0xc750,0xc752,0xc753,0xc755,0xc757,0xc759,0xc75b,0xc75d,
  0xc75f,0xc761,0xc763,0xc765,0xc767,0xc768,0xc76a,0xc76c,
  0xc76e,0xc770,0xc772,0xc774,0xc776,0xc778,0xc77a,0xc77c,
  0xc77f,0xc782,0xc784,0xc82b,0xc82d,0xc830,0xc832,0xc834,
  0xc837,0xc839,0xc83b,0xc83e,0xc83f,0xc842,0xc845,0xc848,
  0xc84b,0xc84d,0xc850,0xc852,0xc854,0xc857,0xc859,0xc85c,
  0xc85e,0xc860,0xc862,0xc865,0xc867,0xc86a,0xc871,0xc873,
  0xc874,0xc877,0xc879,0xc87b,0xc87e,0xc880]

def certificate (r : ROM) := pcs.all (valid r pcs)

def write (m : RAM) (a : Nat) (v : Byte) : RAM :=
  fun i => if i = a then v else m i

/-- Only the single and group ID stores retain data flow.
The first receives an ordinary ID. The second copies the group
selection from scratch RAM. At the corresponding flag store,
the same slot must already have received its new ID. -/
def Source (p k : Nat) (m : RAM) (v : Byte) :=
  (p = 0xc208 → v ≠ 52) ∧ (p = 0xc75d → v = m 1) ∧
  (p = 0xc20c ∨ p = 0xc77a → m (22+k) ≠ 52)

/-- Matched calls, arbitrary branch outcomes and other store values.
Each indexed store can independently select any enemy slot. -/
inductive Path (r : ROM) : Nat → RAM → RAM → Prop where
  | done : instruction r p = .ret → Path r p m m
  | pass : instruction r p = .edges xs → (.pass,q) ∈ xs →
      Path r q m n → Path r p m n
  | store : instruction r p = .edges xs → (.store a,q) ∈ xs →
      k ≤ width r p → Source p k m v → Path r q (write m (a+k) v) n → Path r p m n
  | call : instruction r p = .edges xs → (.call a,q) ∈ xs →
      Path r a m t → Path r q t n → Path r p m n

theorem preserves (ok : certificate r = true) (path : Path r p m n)
    (entry : p ∈ pcs) (field : i ∈ fields) : m i = n i := by
  have next {p xs e q} (mem : p ∈ pcs) (d : instruction r p = .edges xs)
      (edge : (e,q) ∈ xs) := by
    have h := List.all_eq_true.mp ok p mem
    simp only [valid,d,List.all_eq_true] at h
    exact h _ edge
  induction path with
  | done => rfl
  | pass d edge _ ih =>
    have h := next entry d edge
    simp only [Bool.and_eq_true,List.contains_iff_mem] at h
    exact ih h.1.1
  | store d edge bound _ _ ih =>
    have h := next entry d edge
    simp only [Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
      Bool.or_eq_true,decide_eq_true_eq] at h
    have outside := h.2.2 i field
    exact Eq.trans (by simp [write]; intro; exfalso; omega) (ih h.1.1)
  | call d edge _ _ callee caller =>
    have h := next entry d edge
    simp only [Bool.and_eq_true,List.contains_iff_mem] at h
    exact (callee h.2.1).trans (caller h.1.1)

theorem noNew (ok : certificate r = true) (path : Path r p m n)
    (entry : p ∈ pcs) (ready : group p = true → m 1 ≠ 52)
    (j : Fin 6) (live : n (22+j.val) = 52) : m (22+j.val) = 52 ∧ m (15+j.val) = n (15+j.val) := by
  have next {p xs e q} (mem : p ∈ pcs) (d : instruction r p = .edges xs)
      (edge : (e,q) ∈ xs) := by
    have h := List.all_eq_true.mp ok p mem
    simp only [valid,d,List.all_eq_true] at h
    exact h _ edge
  have step {p q} (h : follows p q = true) (g : group q = true) : group p = true := by
    simpa [follows,g] using h
  induction path with
  | done => exact ⟨live,rfl⟩
  | pass d edge _ ih =>
    have h := next entry d edge
    simp only [Bool.and_eq_true,List.contains_iff_mem] at h
    exact ih h.1.1 (fun g => ready (step h.1.2 g)) live
  | @store p xs q k m v a _ d edge bound source _ ih =>
    have h := next entry d edge
    simp only [Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
      Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    have outside := h.2.2 1 (by decide)
    have keep : write m (a+k) v 1 = m 1 := by simp [write]; intro; exfalso; omega
    obtain ⟨eq,flag⟩ := ih h.1.1 (fun g => by rw [keep]; exact ready (step h.1.2 g)) live
    have old : m (22+j.val) = 52 := by
      unfold write at eq
      split at eq
      · rcases h.2.1.1.2 with ((lt|gt)|direct)|member
        · omega
        · omega
        · exact (source.1 direct eq).elim
        · exact (ready (by rw [member]; decide) ((source.2.1 member).symm.trans eq)).elim
      exact eq
    refine ⟨old,Eq.trans ?_ flag⟩
    unfold write
    split
    · rcases h.2.1.2 with (lt|gt)|⟨addr,pc⟩
      · omega
      · omega
      exact (source.2.2 pc (by rw [show k = j.val by omega]; exact old)).elim
    rfl
  | call d edge sub _ callee caller =>
    have h := next entry d edge
    simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at h
    have same := preserves ok sub h.2.1 (show 1 ∈ fields by decide)
    obtain ⟨mid,f⟩ := caller h.1.1 (fun g => by rw [← same]; exact ready (step h.1.2 g)) live
    obtain ⟨id,g⟩ := callee h.2.1 (by simp [h.2.2]) mid
    exact ⟨id,g.trans f⟩

end Speedrun.Warps.EnemyInit
#print axioms Speedrun.Warps.EnemyInit.noNew
#print axioms Speedrun.Warps.EnemyInit.preserves
