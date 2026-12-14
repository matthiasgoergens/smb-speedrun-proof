import Speedrun.CastleParser

namespace Speedrun.Warps.CastleRender.Classifier
open Selector

/-- Observe the index before STA $00, the cursor, the three slot
statuses and the slot selector. The classifier can also edit $0745. -/
structure Report where
  index : Nat
  cursor : Byte
  first : Byte
  second : Byte
  third : Byte
  slot : Byte
  deriving DecidableEq

def report (s : CPU) (i : Nat) : Report :=
  ⟨i,s.ram 0x72c,s.ram 0x730,s.ram 0x731,s.ram 0x732,s.ram 8⟩

def observe (s : CPU) := report s ((s.a.toNat + (s.ram 7).toNat)%256)

def classify (r : ROM) (s : CPU) (test : Report → Bool) :=
  execute r (.before 0x9616) (fun t ↦ test (observe t)) 48 0x959d s 0 []

def fetch (r : ROM) (p : Nat) (m : RAM) (k : Byte → Bool) :=
  let a := p%65536
  if 0x8000 ≤ a then k (BitVec.ofNat 8 (r a))
  else if a < 0x800 then k (m a) else false

def shift (a : Byte) := a >>> 1 >>> 1 >>> 1 >>> 1

/-- Keep the RAM argument at each read. In particular the handler
for group 112 can reload the second byte after storing to $00. -/
def tree (s : CPU) (read : RAM → (Byte → Bool) → Bool)
    (a : Byte) (test : Nat → Bool) :=
  let out := fun (v g : Byte) ↦ test ((v.toNat+g.toNat)%256)
  let group := fun (g : Byte) ↦
    let t := s.store 7 g
    choose (inv (equal a 14))
      (choose (inv (equal a 13))
        (choose (ge a 12)
          (read t.ram fun b ↦ out (shift (mask b 112)) g)
          (read t.ram fun b ↦
            let h := mask b 112
            choose (inv (equal h 0))
              (choose (inv (equal h 112)) (out (shift h) g)
                (read (t.store 0 h).ram fun c ↦
                  choose (equal (mask c 8) 0) (out (shift h) g) (out (shift 0) g)))
              (read (t.store 7 22).ram fun c ↦ out (mask c 15) 22)))
        (let u := t.store 7 34
         read u.ram fun b ↦ choose (equal (mask b 64) 0) false
           (read u.ram fun c ↦
             let h := mask c 127
             let last := out (mask h 63) 34
             choose (inv (equal h 75)) last last)))
      (out 46 0)
  choose (equal a 15) (group 16) (choose (equal a 12) (group 8) (group 0))

def symbolic (r : ROM) (s : CPU) (test : Report → Bool) :=
  fetch r (ptr s+s.y.toNat) s.ram fun a ↦
    choose (equal a 253) false
      (tree s (fetch r (ptr s+(inc s.y).toNat)) (mask a 15) (fun i ↦ test (report s i)))

def Code (r : ROM) := ∀ s test, classify r s test = symbolic r s test

/-- When both reads are in PRG, repeated reads of the second byte
return the same value, independently of the intervening stores. -/
def formula (a b : Byte) : Option Nat :=
  let out := fun (v g : Byte) ↦ some ((v.toNat+g.toNat)%256)
  let group := fun (g : Byte) ↦
    if inv (equal a 14) then
      if inv (equal a 13) then
        let h := mask b 112
        if ge a 12 then out (shift h) g
        else if inv (equal h 0) then
          if inv (equal h 112) then out (shift h) g
          else if equal (mask b 8) 0 then out (shift h) g else out (shift 0) g
        else out (mask b 15) 22
      else if equal (mask b 64) 0 then none else out (mask (mask b 127) 63) 34
    else out 46 0
  if equal a 15 then group 16 else if equal a 12 then group 8 else group 0

theorem constant (s : CPU) (a b : Byte) (test : Nat → Bool) :
    tree s (fun _ k ↦ k b) a test = (formula a b).any test := by
  simp only [tree,formula,choose,ite_self,apply_ite (Option.any test)]
  all_goals rfl

def agrees (r : ROM) (a b : Nat) :=
  key r a b == some ((formula (BitVec.ofNat 8 a) (BitVec.ofNat 8 b)).getD 256)

def agreement (r : ROM) := (List.range 16).all fun a ↦ (List.range 256).all (agrees r a)

def next (s : CPU) := ptr s + (inc s.y).toNat

def projected (r : ROM) (s : CPU) :=
  let a := BitVec.ofNat 8 (r (ptr s+s.y.toNat))
  if equal a 253 then none else formula (mask a 15) (BitVec.ofNat 8 (r (next s)))

theorem run (code : Code r) (lo : 0x8000 ≤ ptr s) (hi : ptr s + 255 < 65536)
    (test : Report → Bool) :
    classify r s test = (projected r s).any (fun i ↦ test (report s i)) := by
  have get (y : Byte) : fetch r (ptr s+y.toNat) =
      fun _ k ↦ k (BitVec.ofNat 8 (r (ptr s+y.toNat))) := by
    funext m k
    unfold fetch
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
  rw [code,symbolic,get,get]
  dsimp only
  rw [constant,choose,projected]
  unfold next
  split <;> rfl

def Completed (r : ROM) (s t : CPU) :=
  ∀ test, classify r s test = test (observe t)

theorem Completed.result (code : Code r) (lo : 0x8000 ≤ ptr s) (hi : ptr s+255 < 65536)
    (done : Completed r s t) :
    ∃ i, projected r s = some i ∧ observe t = report s i := by
  have h := done (fun b ↦ decide (b = observe t))
  rw [run code lo hi] at h
  cases eq : projected r s with
  | none => simp [eq] at h
  | some i =>
    simp [eq] at h
    exact ⟨i,rfl,h.symm⟩

theorem Completed.fields {x : Byte} (code : Code r)
    (lo : 0x8000 ≤ ptr s) (hi : ptr s+255 < 65536) (small : x.toNat < 3)
    (done : Completed r s t) :
    t.ram 0x72c = s.ram 0x72c ∧ fresh t x = fresh s x ∧ t.ram 8 = s.ram 8 := by
  obtain ⟨i,_,eq⟩ := done.result code lo hi
  refine ⟨congrArg Report.cursor eq,?_,congrArg Report.slot eq⟩
  have slots : x = 0 ∨ x = 1 ∨ x = 2 :=
    (show ∀ b : Byte, b.toNat < 3 → b = 0 ∨ b = 1 ∨ b = 2 by decide +kernel) _ small
  rcases slots with rfl|rfl|rfl
  · exact congrArg BitVec.msb (congrArg Report.first eq)
  · exact congrArg BitVec.msb (congrArg Report.second eq)
  · exact congrArg BitVec.msb (congrArg Report.third eq)

unseal mask in
theorem Completed.index (code : Code r) (same : agreement r = true)
    (lo : 0x8000 ≤ ptr s) (hi : ptr s+255 < 65536)
    (second : r (next s) < 256) (done : Completed r s t) :
    key r (r (ptr s+s.y.toNat)) (r (next s)) = some (observe t).index := by
  obtain ⟨i,out,eq⟩ := done.result code lo hi
  unfold projected at out
  dsimp only at out
  split at out
  · contradiction
  have low (n : Nat) : mask (BitVec.ofNat 8 n) 15 = BitVec.ofNat 8 (n%16) := by
    have h : ∀ b : Byte, mask b 15 = BitVec.ofNat 8 (b.toNat%16) := by decide +kernel
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp
  rw [low] at out
  let a := r (ptr s+s.y.toNat)
  have hit := List.all_eq_true.mp (List.all_eq_true.mp same (a%16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))) _ (List.mem_range.mpr second)
  unfold agrees at hit
  rw [beq_iff_eq,out] at hit
  rw [eq]
  simpa [key,a,report] using hit

/-- The LDY for a continuing slot and the branch around it for a
fresh slot are checked with the parser's position contract. LDX
at $959D immediately overwrites X. -/
def selectedY (s : CPU) (x : Byte) :=
  if fresh s x then s.y else s.ram (0x72d+x.toNat)

def Stage (r : ROM) (s : CPU) (x : Byte) (t : CPU) :=
  Completed r (s.ldy (selectedY s x)) t

theorem Stage.fields {x : Byte} (code : Code r)
    (lo : 0x8000 ≤ ptr s) (hi : ptr s+255 < 65536) (small : x.toNat < 3)
    (h : Stage r s x t) :
    t.ram 0x72c = s.ram 0x72c ∧ fresh t x = fresh s x ∧ t.ram 8 = s.ram 8 :=
  Completed.fields (s := s.ldy (selectedY s x)) code lo hi small h

theorem Stage.index (code : Code r) (same : agreement r = true)
    (lo : 0x8000 ≤ ptr s) (hi : ptr s+255 < 65536)
    (bytes : ∀ p, 0x8000 ≤ p → p < 65536 → r p < 256)
    (valid : (selectedY s x).toNat < 255) (h : Stage r s x t) :
    let p := ptr s + (selectedY s x).toNat
    key r (r p) (r (p+1)) = some (observe t).index := by
  have addr : next (s.ldy (selectedY s x)) = ptr s + (selectedY s x).toNat + 1 := by
    change ptr s + (inc (selectedY s x)).toNat = _
    simp [inc,Nat.mod_eq_of_lt (show (selectedY s x).toNat + 1 < 256 by omega),Nat.add_assoc]
  have small := bytes (next (s.ldy (selectedY s x))) (by omega) (by omega)
  have eq := Completed.index (s := s.ldy (selectedY s x)) code same lo hi small h
  rw [addr] at eq
  exact eq

end Speedrun.Warps.CastleRender.Classifier
#print axioms Speedrun.Warps.CastleRender.Classifier.Completed.index
#print axioms Speedrun.Warps.CastleRender.Classifier.Completed.fields
