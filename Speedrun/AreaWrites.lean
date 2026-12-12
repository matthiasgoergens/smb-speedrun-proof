import Speedrun.Background

namespace Speedrun.Selector.AreaWrites
open Background

def word (r : ROM) (p : Nat) := r p + 256 * r (p+1)

def count (p : Nat) := if p = 0x9664 then 47 else if p = 0x9743 then 3 else 0

def target (r : ROM) (p i : Nat) := word r (p+3+2*i)

/-- The two JumpEngine calls consume their return addresses. Allow
every object and style handler in the respective tables. The caller
must keep the index within the selected table. Fuse the immediate
control stores so that the stored value is determined by the PRG. -/
def instruction (r : ROM) (p : Nat) : Flow :=
  let op := r p
  let addr := word r (p+1)
  if p = 0x9a09 || p = 0x89bd then
    if op == 0xa9 && r (p+2) == 0x8d && word r (p+3) == 0x773 then
      .edges [(.transfer (r (p+1)), p+5)]
    else .unknown
  else match op with
  | 0x20 => if addr = 0x8e04 then
      if count p = 0 then .unknown else
      .edges ((List.range (count p)).map fun i => (.pass,target r p i))
    else decode r p
  | 0x94 | 0x95 | 0xf6 => .edges [(.store 0,p+2)]
  | 0x99 | 0x9d | 0xde | 0xce | 0x8e => .edges [(.store addr,p+3)]
  | 0x91 => if r (p+1) = 6 then .edges [(.store 0x500,p+2)] else .unknown
  | 0x46 | 0xe6 => .edges [(.store (r (p+1)),p+2)]
  | 0x24 | 0xc4 | 0xe0 => .edges [(.pass,p+2)]
  | 0x0d | 0x6d | 0xcd => .edges [(.pass,p+3)]
  | _ => decode r p

/-- Zero-page indexed writes wrap in zero page. Give all other
absolute indices their full range except in the metatile and area
object arrays. For ($06),Y use page five and arbitrary low byte and Y. -/
def width (r : ROM) (p a : Nat) :=
  match r p with
  | 0x94 | 0x95 | 0xf6 => 255
  | 0x99 | 0x9d | 0xde =>
    if a = 0x6a1 ∨ a = 0x6a2 then 124
    else if a = 0x72d ∨ a = 0x730 ∨ a = 0x736 then 60
    else 255
  | 0x91 => 510
  | _ => 0

def put (m : RAM) (a : Nat) (b : Byte) : RAM := fun i => if i = a then b else m i

/-- JumpEngine overwrites two zero-page pointers. Its stack effects
remain outside the RAM projection, as for other matched calls. -/
def jumped (p q : Nat) (m : RAM) :=
  let byte := BitVec.ofNat 8
  let u := put (put m 4 (byte (p+2))) 5 (byte ((p+2)/256))
  put (put u 6 (byte q)) 7 (byte (q/256))

def passRAM (p q : Nat) (m : RAM) :=
  if count p = 0 then m else jumped p q m

def jump (r : ROM) (p i : Nat) (s : CPU) (test : Nat → RAM → Bool) :=
  execute r (.call p 0x8e04) (fun t =>
    execute r (.before 0x8e16) (fun u =>
      test ((u.ram 6).toNat + 256 * (u.ram 7).toNat) u.ram)
      16 0x8e04 t 0 [BitVec.ofNat 8 (p+2),BitVec.ofNat 8 ((p+2)/256)])
    1 p {s with a := BitVec.ofNat 8 i} 0 []

def JumpCode (r : ROM) (p : Nat) (size : Nat) : Prop :=
  count p = size ∧ ∀ (s : CPU) test (i : Fin size),
    jump r p i.val s test = test (target r p i.val) (jumped p (target r p i.val) s.ram)

inductive Trace (r : ROM) : Nat → RAM → RAM → Prop where
  | done : instruction r p = .ret → Trace r p m m
  | pass : instruction r p = .edges xs → (.pass,q) ∈ xs →
      Trace r q (passRAM p q m) n → Trace r p m n
  | store : instruction r p = .edges xs → (.store a,q) ∈ xs → k ≤ width r p a →
      Trace r q (put m (a+k) b) n → Trace r p m n
  | call : instruction r p = .edges xs → (.call a,q) ∈ xs →
      Trace r a m u → Trace r q u n → Trace r p m n
  | control : instruction r p = .edges xs → (.transfer b,q) ∈ xs →
      Trace r q (put m 0x773 (BitVec.ofNat 8 b)) n → Trace r p m n

abbrev Pages := Nat → List Nat

def contains (pcs : Pages) (p : Nat) := (pcs (p / 64)).contains p

def edgeOK (r : ROM) (pcs : Pages) (render : Bool) (p : Nat) (e : Event × Nat) :=
  contains pcs e.2 && match e.1 with
  | .pass => !render || e.2 != 0x89c2
  | .store a =>
    let hi := a + width r p a
    hi < 2048 && (hi < 0x71f || 0x71f < a) && (hi < 0x773 || 0x773 < a) &&
      (!render || e.2 != 0x89c2)
  | .call a => contains pcs a && !render
  | .transfer b => if render then b == 6 && e.2 == 0x89c2 else b == 8

def valid (r : ROM) (pcs : Pages) (render : Bool) (p : Nat) :=
  match instruction r p with
  | .unknown => false
  | .ret => !render || p == 0x89c2
  | .edges xs => (!render || p != 0x89c2) && xs.all (edgeOK r pcs render p)

def checked (r : ROM) (pcs : Pages) (render : Bool) :=
  ∀ page, (pcs page).all (valid r pcs render) = true

end Speedrun.Selector.AreaWrites
