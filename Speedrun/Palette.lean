import Speedrun.Background

namespace Speedrun.Selector.Palette
open Background

/-- At fuel seven an RTS is reachable only on a skip. Otherwise stop
just before TAY. The gate executes no stores on either path. -/
def gate (r : ROM) (s : CPU) (test : Bool → RAM → Bool) :=
  run r .rts (test false) 7 0x89e1 s ||
  run r (.before 0x89ee) (test true) 7 0x89e1 s

def branches (s : CPU) (skip update : Bool) :=
  choose (inv (equal (mask (s.ram 9) 7) 0)) skip
    (choose (ge (s.ram 0x300) 49) skip update)

def finish (r : ROM) (s : CPU) (test : Byte → Bool) :=
  run r .rts (fun m => test (m 0x300)) 12 0x8a20 s

def pcs := [0x89ee,0x89ef,0x89f2,0x89f5,0x89f6,0x89f7,0x89f9,0x89fb,
  0x89fe,0x8a00,0x8a02,0x8a05,0x8a06,0x8a07,0x8a08,0x8a0b,0x8a0e,
  0x8a0f,0x8a10,0x8a12,0x8a14,0x8a17,0x8a1a,0x8a1d,0x8a20]

def instruction (r : ROM) (p : Nat) : Flow :=
  if r p = 0x9d then .edges [(.store (r (p+1) + 256 * r (p+2)),p+3)]
  else decode r p

def width (r : ROM) (p : Nat) := if r p = 0x9d then 255 else 0

def valid (r : ROM) (p : Nat) :=
  if p = 0x8a20 then true else
  match instruction r p with
  | .edges xs => xs.all fun e => pcs.contains e.2 && match e.1 with
    | .pass => true
    | .store a => a + width r p < 2048 && (a + width r p < 0x300 || 0x300 < a)
    | _ => false
  | _ => false

/-- Both outcomes of both loops, arbitrary X at every indexed store.
Only preservation of the queue cursor is needed here. -/
inductive Body (r : ROM) : Nat → RAM → RAM → Prop where
  | done : Body r 0x8a20 m m
  | pass : p ≠ 0x8a20 → instruction r p = .edges xs → (.pass,q) ∈ xs →
      Body r q m n → Body r p m n
  | store : p ≠ 0x8a20 → instruction r p = .edges xs → (.store a,q) ∈ xs →
      k ≤ width r p → Body r q (fun i => if i = a+k then v else m i) n → Body r p m n

structure Code (r : ROM) : Prop where
  entry : ∀ s test, gate r s test =
    (branches s (test false s.ram) false || branches s false (test true s.ram))
  middle : pcs.all (valid r) = true
  exit : ∀ s test, finish r s test =
    let v := test (arithmetic (s.ram 0x300) 7 true false).1
    let next := BitVec.ofNat 8 ((s.ram 0x6d4).toNat + 1)
    choose (inv (ge next 6)) v v

theorem preserve (code : Code r) (tr : Body r p m n) (mem : p ∈ pcs) :
    n 0x300 = m 0x300 := by
  induction tr with
  | done => rfl
  | pass ne d edge _ ih =>
    have h := List.all_eq_true.mp code.middle _ mem
    simp only [valid,ne,↓reduceIte,d,List.all_eq_true] at h
    exact ih (List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp (h _ edge)).1)
  | store ne d edge bound _ ih =>
    have h := List.all_eq_true.mp code.middle _ mem
    simp only [valid,ne,↓reduceIte,d,List.all_eq_true] at h
    have ok := h _ edge
    simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.or_eq_true,decide_eq_true_eq] at ok
    rw [ih ok.1]
    dsimp only
    split <;> first | rfl | omega

inductive Run (r : ROM) (s : CPU) : Byte → Prop where
  | skip : (∀ test, gate r s test = test false m) → Run r s (m 0x300)
  | update : (∀ test, gate r s test = test true m) → Body r 0x89ee m t.ram →
      (∀ test, finish r t test = test b) → Run r s b

def due (m : RAM) := mask (m 9) 7 == 0 && (m 0x300).toNat ≤ 48

theorem exactCursor (code : Code r) (tr : Run r s b) :
    b.toNat = (s.ram 0x300).toNat + if due s.ram then 7 else 0 := by
  have gateEq (test : Bool → RAM → Bool) :
      gate r s test = test (due s.ram) s.ram := by
    rw [code.entry]
    simp only [branches,due,choose,inv,equal,ge]
    have cmp : ∀ v : Byte, decide (v ≥ 49) = !decide (v.toNat ≤ 48) := by decide +kernel
    rw [cmp]
    cases mask (s.ram 9) 7 == 0 <;> cases decide ((s.ram 0x300).toNat ≤ 48) <;> simp
  cases tr with
  | @skip m entry =>
    have eq := entry (fun took n => !took && n 0x300 == m 0x300)
    rw [gateEq] at eq
    simp at eq
    simp [eq.1,eq.2]
  | @update m t b entry tr result =>
    have eq := entry (fun took n => took && n 0x300 == m 0x300)
    rw [gateEq] at eq
    simp at eq
    have hi := eq.1
    simp [due] at hi
    have out := result (fun v => v == b)
    rw [code.exit] at out
    simp [choose,arithmetic,preserve code tr (by decide),← eq.2] at out
    rw [← out]
    simp [eq.1]
    omega

end Speedrun.Selector.Palette

#print axioms Speedrun.Selector.Palette.exactCursor
