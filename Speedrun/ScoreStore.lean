import Speedrun.Score

namespace Speedrun.Selector.Score
open Index

/-- Requirements at a program point, and cells to preserve until
return. The table dispatch is allowed to overwrite the pointer. -/
def needs (p : Nat) : List Nat :=
  if p = 0xbd75 then [0x753] else
  let ptr := between p 0xbced 0xbd78 || p == 0xbd9b || p == 0xbe02 ||
             between p 0xbe1f 0xbe35 || p == 0xde05 || between p 0xde1c 0xde20
  let vine := between p 0xbced 0xbd78 || between p 0xbd9b 0xbdbd ||
              between p 0x8e04 0x8e16 || between p 0xbddf 0xbde4 ||
              between p 0xb91e 0xb935
  [0x753] ++ (if ptr then [7] else []) ++ (if vine then [0x398] else [])

def keeps (p : Nat) : List Nat :=
  let ptr := between p 0x8a6b 0x8b07 || between p 0x863f 0x8642 ||
             between p 0xbd84 0xbd9a || between p 0xbdf6 0xbe01
  let vine := !(between p 0xbced 0xbd78 || between p 0xbd9b 0xbdbd ||
                between p 0x8e04 0x8e16 || between p 0xbddf 0xbde4 ||
                between p 0xb91e 0xb941)
  [0x753] ++ (if ptr then [7] else []) ++ (if vine then [0x398] else [])

def mark (p : Nat) : Mark :=
  if p = 0xbc06 ∨ p = 0xbc2a then .player
  else if p == 0xbc09 || p == 0xbc2d || between p 0x8f5f 0x8f66 then .initial
  else if between p 0x8f68 0x8f78 || between p 0x8f87 0x8f94 then .digit
  else if p = 0x8f79 then .lower
  else if p = 0x8f7a then .branch
  else if between p 0xb938 0xb93e then .vine
  else .none

def invariant (i : Nat) (b : Byte) :=
  if i = 7 then b = 5 else if i = 0x398 then b.toNat ≤ 83 else b.toNat ≤ 1

def Ready (p : Nat) (m : RAM) := ∀ i ∈ needs p, invariant i (m i)
def Stable (p : Nat) (m n : RAM) := ∀ i ∈ keeps p, m i = n i

def subset (xs ys : List Nat) := xs.all ys.contains

theorem member (ok : subset xs ys = true) (mem : i ∈ xs) : i ∈ ys :=
  List.contains_iff_mem.mp (List.all_eq_true.mp ok _ mem)

inductive Mode where
  | direct | x | y | buffer | digit | vine | graphics (hi : Nat)

/-- Only the graphics buffer indices still have external limits.
The largest allowed write is $0397, just before the vine counter. -/
def mode (r : ROM) (p : Nat) : Mode :=
  match source r p with
  | .direct => .direct
  | .x => .x
  | .y => .y
  | .external _ =>
    if r p = 0x91 then .buffer
    else if p = 0x8f75 ∧ r p = 0x99 then .digit
    else if p = 0xb93e ∧ r p = 0x99 then .vine
    else if p ≤ 0x8b02 then .graphics 141
    else if p ≤ 0x8f55 then .graphics 147
    else .graphics 156

def Writes (d : Mode) (m : RAM) (s : Reg) (a addr : Nat) : Prop :=
  match d with
  | .direct => addr = a
  | .x => addr = a + s.x.toNat
  | .y | .digit | .vine => addr = a + s.y.toNat
  | .buffer => addr = ((m 6).toNat + 256 * (m 7).toNat + s.y.toNat) % 65536
  | .graphics hi => a ≤ addr ∧ addr ≤ a + hi

def largest : Mode → Nat
  | .direct => 0
  | .x | .y => 255
  | .buffer => 510
  | .digit => 29
  | .vine => 83
  | .graphics hi => hi

def certified (d : Mode) (src : Source) (p a : Nat) : Bool :=
  match d,src with
  | .direct,.direct | .x,.x | .y,.y => true
  | .buffer,.external hi => a == 0x500 && (needs p).contains 7 && 510 ≤ hi
  | .digit,.external hi => mark p == .digit && 29 ≤ hi
  | .vine,.external hi => mark p == .vine && 83 ≤ hi
  | .graphics k,.external hi => k ≤ hi
  | _,_ => false

theorem offset {d : Mode} (ok : certified d src p a = true)
    (ready : Ready p m) (h : holds (mark p) s) (writeAt : Writes d m s a addr) :
    a ≤ addr ∧ addr ≤ a + largest d ∧ Offset src s (addr-a) := by
  cases d <;> cases src <;> simp [certified,Writes,largest,Offset] at ok writeAt ⊢
  all_goals try omega
  all_goals first
    | have hi : m 7 = 5 := by simpa [invariant] using ready 7 ok.1.2
      rw [hi] at writeAt
      simp at writeAt
      omega
    | rw [ok.1] at h
      simp [holds] at h
      omega

end Speedrun.Selector.Score
