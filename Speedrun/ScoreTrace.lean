import Speedrun.ScoreStore

namespace Speedrun.Selector.Score
open Background BlockWrites

abbrev Step := Nat → Nat → RAM → Index.Reg → RAM → Index.Reg → Prop

def forget : Step := fun _ _ _ _ _ _ => True

/-- Refine the index model by following both score tables, the digit
loop and the live pointer and vine cells. Only the graphics stores
use externally supplied address bounds. -/
inductive Trace (r : ROM) (stepAt : Step)
    (storeAt : Nat → RAM → Index.Reg → Nat → Nat → Byte → Prop) :
    Nat → RAM → Index.Reg → RAM → Index.Reg → Prop where
  | done : instruction r p = .ret → Trace r stepAt storeAt p m s m s
  | pass : instruction r p = .edges xs → (.pass,q) ∈ xs →
      ((Index.op r p q).taken = true → s.zero = false) →
      Update (change r p q) m s (Index.advance (Index.op r p q) m s free) →
      stepAt p q m s m (Index.advance (Index.op r p q) m s free) →
      Trace r stepAt storeAt q m (Index.advance (Index.op r p q) m s free) n t → Trace r stepAt storeAt p m s n t
  | store : instruction r p = .edges xs → (.store a,q) ∈ xs →
      storeAt p m s a addr v →
      Update (change r p q) m s (Index.advance (Index.op r p q) m s free) →
      stepAt p q m s (write m addr (Index.value r p s v)) (Index.advance (Index.op r p q) m s free) →
      Trace r stepAt storeAt q (write m addr (Index.value r p s v)) (Index.advance (Index.op r p q) m s free) n t →
      Trace r stepAt storeAt p m s n t
  | call : instruction r p = .edges xs → (.call a,q) ∈ xs →
      Trace r stepAt storeAt a m s u w → Trace r stepAt storeAt q u w n t → Trace r stepAt storeAt p m s n t
  | jump : Head.Arrives r q → Trace r stepAt storeAt q m s n t → Trace r stepAt storeAt 0x8e16 m s n t

abbrev Run (r : ROM) := Trace r forget fun p m s a addr _ => Writes (mode r p) m s a addr

def live (p q : Nat) := needs q ++ keeps p

def link (p q : Nat) (out : Mark) :=
  subset (needs q) (needs p) && subset (keeps p) (keeps q) &&
  (mark q == .none || out == mark q)

def step (r : ROM) (p q : Nat) :=
  let c := change r p q
  let vine := match c with
    | .vine => (needs p).contains 0x398
    | _ => true
  vine && (needs p).contains 0x753 && link p q (output c (mark p))

def edgeOK (r : ROM) (p : Nat) (e : Event × Nat) :=
  let q := e.2
  match e.1 with
  | .pass => step r p q
  | .store a => step r p q && certified (mode r p) (Index.source r p) p a &&
      (live p q).all (fun i => i < a || a + largest (mode r p) < i)
  | .call a => link p q .none && link p a (mark p) && subset (live p q) (keeps a)
  | .transfer _ => false

def valid (r : ROM) (p : Nat) :=
  match instruction r p with
  | .ret => true
  | .edges xs => xs.all (edgeOK r p)
  | .unknown => p == 0x8e16 && Head.destinations.all (fun q => link p q (mark p))

def checked (r : ROM) (pcs : List Nat) := pcs.all (valid r)

end Speedrun.Selector.Score
