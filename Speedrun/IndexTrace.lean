import Speedrun.IndexStore

namespace Speedrun.Selector.Index
open Background BlockWrites

/-- Track the caller's need to recover the saved block slot while
updating the score. A coin collected directly has no such requirement. -/
def context (p : Nat) := (0xbbfe ≤ p && p ≤ 0xbc48) || (0x8f06 ≤ p && p ≤ 0x8f96)

def between (p lo hi : Nat) := lo ≤ p && p ≤ hi

def pre (p : Nat) (save : Bool) : Bounds :=
  let x :=
    if between p 0xbcf3 0xbcfa || between p 0xbd02 0xbd70 ||
       between p 0xbd84 0xbd9a || between p 0xbd9e 0xbdbd ||
       between p 0xbdf6 0xbe01 || between p 0xbe05 0xbe0c ||
       between p 0xbe22 0xbe35 || between p 0xbe3d 0xbe6f ||
       between p 0xbb38 0xbb95 || between p 0x8e04 0x8e16 ||
       (save && p == 0xbc48) then 1
    else if between p 0xb91e 0xb920 || between p 0xbde1 0xbde4 then 5
    else if between p 0xb922 0xb933 then 8
    else 255
  let y :=
    if between p 0xbb86 0xbb8b then Range.scan
    else if p = 0xbb8c then .dec
    else if p = 0xbb8e then .tested
    else if between p 0xbb92 0xbb95 || between p 0xbb3b 0xbb4e ||
            between p 0xbb54 0xbb76 then .small
    else .any
  ⟨x,y,if p = 0xbd7e ∨ p = 0xbd80 then 1 else 255,if save || p == 0xbb7d then 1 else 255⟩

def post (p : Nat) (save : Bool) : Bounds :=
  let x := if between p 0xbb38 0xbb95 || between p 0xbd84 0xbd9a ||
              between p 0xbdf6 0xbe01 || between p 0xbe1f 0xbe40 ||
              (save && between p 0xbbfe 0xbc48) then 1 else 255
  ⟨x,if between p 0xbb84 0xbb95 then .small else .any,255,if save then 1 else 255⟩

/-- This projection retains X, Y, selected accumulator and zero flag
updates, and writes to ordinary RAM. Call and return stack traffic is
omitted. Free register values deliberately include unreachable cases. -/
inductive Run (r : ROM) : Nat → RAM → Reg → RAM → Reg → Prop where
  | done : instruction r p = .ret → Run r p m s m s
  | pass : instruction r p = .edges xs → (.pass,q) ∈ xs →
      ((op r p q).taken = true → s.zero = false) →
      Run r q m (advance (op r p q) m s free) n t → Run r p m s n t
  | store : instruction r p = .edges xs → (.store a,q) ∈ xs →
      Offset (source r p) s k →
      Run r q (write m (a+k) (value r p s v)) (advance (op r p q) m s free) n t →
      Run r p m s n t
  | call : instruction r p = .edges xs → (.call a,q) ∈ xs →
      Run r a m s u w → Run r q u w n t → Run r p m s n t
  | jump : Head.Arrives r q → Run r q m s n t → Run r 0x8e16 m s n t

def link (p : Nat) (save : Bool) (b : Bounds) (q : Nat) :=
  (!save || context q) && implies b (pre q save) && implies (post q save) (post p save)

def edgeOK (r : ROM) (p : Nat) (save : Bool) (e : Event × Nat) :=
  let b := pre p save
  let q := e.2
  match e.1 with
  | .pass => link p save (next b (op r p q)) q
  | .store a => !(op r p q).taken && safeStore r b p a &&
      link p save (afterStore r b p q a) q
  | .call a =>
    let needed := save || p == 0xbb7d
    (!needed || context a) && implies b (pre a needed) &&
      link p save (post a needed) q
  | .transfer _ => false

def validAt (r : ROM) (p : Nat) (save : Bool) :=
  match instruction r p with
  | .ret => implies (pre p save) (post p save)
  | .edges xs => xs.all (edgeOK r p save)
  | .unknown => p == 0x8e16 &&
      Head.destinations.all (link p save (pre p save))

def valid (r : ROM) (p : Nat) :=
  validAt r p false && (!context p || validAt r p true)

def checked (r : ROM) (pcs : List Nat) :=
  instruction r 0x8e16 == Flow.unknown && pcs.all (valid r)

end Speedrun.Selector.Index
