import Speedrun.Helper
import Speedrun.HeadDispatch

namespace Speedrun.Selector.BlockWrites
open Background

/-- Inclusive upper bounds at each indexed write, not at routine entry.
Give the score modifier area all byte indices. For block objects allow
both slots. Other sprite writes can use slots 0 through 8. -/
def limit (pc : Nat) : Nat :=
  if pc ≤ 0x8b02 then 245
  else if pc ≤ 0x8f55 then 251
  else if pc = 0x8f75 then 40
  else if pc ≤ 0x8f91 then 255
  else if pc = 0xb920 then 5  -- LDX #5 at $BDDF before the call to $B91E
  else if pc = 0xb93e then 101
  else if pc = 0xbc43 then 255
  else if pc < 0xbced then 8
  else 1

/-- Store events give the lowest possible address. For ($06),Y
assume $07 = 5 and allow both low byte and Y to vary independently.
The JSR at $BDBD transfers control without a local continuation because
JumpEngine consumes the return address. -/
def instruction (r : ROM) (p : Nat) : Flow :=
  let arg := r (p+1)
  let addr := arg + 256 * r (p+2)
  match r p with
  | 0x94 | 0x95 => if arg + limit p < 256 then .edges [(.store arg,p+2)] else .unknown
  | 0x99 | 0x9d | 0xde | 0xfe => .edges [(.store addr,p+3)]
  | 0x91 => if arg = 6 then .edges [(.store 0x500,p+2)] else .unknown
  | 0x20 => if p = 0xbdbd && addr = 0x8e04 then .edges [(.pass,addr)]
            else decode r p
  | _ => decode r p

def width (r : ROM) (p : Nat) : Nat :=
  match r p with
  | 0x94 | 0x95 | 0x99 | 0x9d | 0xde | 0xfe => limit p
  | 0x91 => 510
  | _ => 0

/-- Finite paths with matched returns. The indirect jump must be
attainable from some matcher input, independently of the current RAM.
Stack traffic is ignored, including the two PLA in JumpEngine. -/
inductive Trace (r : ROM) : Helper where
  | done : instruction r p = .ret → Trace r p m m
  | pass : instruction r p = .edges xs → (.pass,q) ∈ xs →
      Trace r q m n → Trace r p m n
  | store : instruction r p = .edges xs → (.store a,q) ∈ xs →
      k ≤ width r p → Trace r q (write m (a+k) b) n → Trace r p m n
  | call : instruction r p = .edges xs → (.call a,q) ∈ xs →
      Trace r a m t → Trace r q t n → Trace r p m n
  | jump : Head.Arrives r q → Trace r q m n → Trace r 0x8e16 m n

def fields := [0x33,0x45,0x57,0x6d,0x86,0x400,0x705,0x700]

def validEdge (pcs : List Nat) (w : Nat) (edge : Event × Nat)
    (cells : List Nat := fields) : Bool :=
  pcs.contains edge.2 && match edge.1 with
    | .pass => true
    | .store a => a+w < 2048 && cells.all (fun i => i < a || a+w < i)
    | .call a => pcs.contains a
    | .transfer _ => false

def valid (r : ROM) (pcs : List Nat) (p : Nat) (cells : List Nat := fields) : Bool :=
  match instruction r p with
  | .ret => true
  | .unknown => p == 0x8e16
  | .edges xs => xs.all (fun e ↦ validEdge pcs (width r p) e cells)

def checked (r : ROM) (pcs : List Nat) :=
  pcs.contains 0xbced && pcs.contains 0xde05 &&
    Head.destinations.all pcs.contains && pcs.all (fun p ↦ valid r pcs p)

theorem preservesOn {r : ROM} {pcs cells : List Nat}
    (proof : (Head.destinations.all pcs.contains &&
      pcs.all (fun p ↦ valid r pcs p cells)) = true)
    (jump : Head.SafeDispatch r) (run : Trace r a m n) (start : a ∈ pcs)
    (i : Nat) (field : i ∈ cells) : m i = n i := by
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at proof
  have next {p xs e q} (mem : p ∈ pcs) (d : instruction r p = .edges xs)
      (edge : (e,q) ∈ xs) : validEdge pcs (width r p) (e,q) cells = true := by
    have ok := proof.2 p mem
    simp only [valid,d,List.all_eq_true] at ok
    exact ok _ edge
  induction run with
  | done => rfl
  | pass d edge _ ih =>
    have h := next start d edge
    simp [validEdge] at h
    exact ih h
  | store d edge bound _ ih =>
    have h := next start d edge
    simp only [validEdge,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
      Bool.or_eq_true,decide_eq_true_eq] at h
    have outside := h.2.2 i field
    exact Eq.trans (by simp [write]; intro; exfalso; omega) (ih h.1)
  | call d edge _ _ callee caller =>
    have h := next start d edge
    simp [validEdge] at h
    exact (callee h.2).trans (caller h.1)
  | jump arrival _ ih => exact ih (proof.1 _ (Head.destination jump arrival))

theorem preserves_cell {r : ROM} {pcs : List Nat} (proof : checked r pcs = true)
    (jump : Head.SafeDispatch r) (run : Trace r a m n) (start : a ∈ pcs)
    (i : Nat) (field : i ∈ fields) : m i = n i := by
  simp only [checked,Bool.and_eq_true] at proof
  exact preservesOn (pcs := pcs) (cells := fields)
    (by rw [Bool.and_eq_true]; exact ⟨proof.1.2,proof.2⟩) jump run start i field

theorem preserves {r : ROM} {pcs : List Nat} (proof : checked r pcs = true)
    (jump : Head.SafeDispatch r) (entry : a = 0xbced ∨ a = 0xde05)
    (run : Trace r a m n) : Same m n := by
  have mem : a ∈ pcs := by
    simp only [checked,Bool.and_eq_true,List.contains_iff_mem] at proof
    rcases entry with rfl|rfl
    · exact proof.1.1.1
    · exact proof.1.1.2
  have eq := preserves_cell proof jump run mem
  simp only [Same,coord,position,velocity,eq 0x6d (by decide),eq 0x86 (by decide),
    eq 0x400 (by decide),eq 0x57 (by decide),and_self]

def helper (r : ROM) : Helper :=
  fun a => if a = 0xde05 then Trace r a else withHead r (Trace r 0xbced) a

def OrdinaryOrCoin (es : List Event) :=
  ∀ a, Event.transfer a ∈ es → a = 0xdf4b ∨ a = 0xde05

theorem contracts {r : ROM} {hs pcs : List Nat}
    (calls : coverage r hs = true) (blocks : checked r pcs = true)
    (jump : Head.SafeDispatch r) (normal : OrdinaryOrCoin es) :
    Preserves (helper r) ∧ TailContract (helper r) es := by
  constructor
  · intro a b c ok effect
    have ne : a ≠ 0xde05 := by intro eq; subst a; revert ok; decide
    simp only [helper,ne,↓reduceIte] at effect
    exact helper_preserves calls (head := Trace r 0xbced)
      (fun _ _ => preserves blocks jump (.inl rfl)) a b c ok effect
  · intro a tail
    rcases normal a tail with wall | rfl
    · exact .inl wall
    · exact .inr (fun _ _ => preserves blocks jump (.inr rfl))

theorem cap {r : ROM} (code : MotionCode r) (impede : ImpedeBlock r)
    {bg hs pcs : List Nat} (background : certificate r bg = true)
    (calls : coverage r hs = true) (blocks : checked r pcs = true)
    (jump : Head.SafeDispatch r)
    (air : Bool) (s : CPU) (x : Byte) (buttons : Fin 4)
    (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (bounded : (velocity s.ram).bounded false)
    (table : ∃ mode fast intro turn, limits s.ram = NES.physics false mode fast intro turn)
    (left : 640 ≤ coord s.ram)
    {m n : RAM} (entry : ∀ test : Int → Int → Bool,
      motion r air s x (fun b _ => test (coord b) (NES.signedByte (velocity b).speed)) =
        test (coord m) (NES.signedByte (velocity m).speed))
    (path : Path r 0xdc64 es) (normal : OrdinaryOrCoin es)
    (run : Effects r (helper r) es m n) :
    coord n - coord s.ram ≤ 640 := by
  apply Background.cap code impede background air s x buttons filtered bounded table left
    entry _ path _ run
  · exact (contracts calls blocks jump normal).1
  · exact (contracts calls blocks jump normal).2

end Speedrun.Selector.BlockWrites

#print axioms Speedrun.Selector.BlockWrites.cap
