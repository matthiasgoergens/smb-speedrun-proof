import Speedrun.WarpCursor
import Speedrun.EnemyInit

namespace Speedrun.Warps.EnemyHead
open Selector

/-- The parser has a fixed ROM pointer and cursor up to the first
handoff. Keep the exact Y index, propagate constant bytes and
forget every read of mutable data other than the cursor. -/
structure State where
  pc : Nat
  y : Option Nat := none
  a : Option Nat := none
  zero : Option Bool := none
  carry : Option Bool := none
  deriving Repr

def start : State := {pc := 0xc144}

def State.lda (s : State) (v : Option Nat) :=
  {s with a := v, zero := v.map (· == 0)}

def State.ldy (s : State) (v : Option Nat) :=
  {s with y := v, zero := v.map (· == 0)}

def State.compare (s : State) (v : Nat) :=
  {s with zero := s.a.map (· == v), carry := s.a.map (· ≥ v)}

def branch (s : State) (offset : Nat) (take : Option Bool) :=
  let yes := {s with pc := (s.pc+2+offset+(if offset < 128 then 0 else 65280))%65536}
  let no := {s with pc := s.pc+2}
  match take with
  | some true => [yes]
  | some false => [no]
  | none => [yes,no]

/-- Reject unexpected writes, unknown instructions and missing
ROM bytes. The indexed stores are confined to slots 0 through 5
of the coordinate arrays. X itself need never be known. -/
def stepCore (r : ROM) (ptr i : Nat) (s : State) : List State :=
  let b := r (s.pc+1)
  let a := b + 256*r (s.pc+2)
  let t := {s with pc := s.pc+2}
  let u := {s with pc := s.pc+3}
  let v := {s with pc := s.pc+1}
  match r s.pc with
  | 0xac => [u.ldy (if a == 0x739 then some i else none)]
  | 0xb1 =>
    match s.y with
    | none => []
    | some y =>
      let value := r (ptr+y)
      if b == 0xe9 && 0x8000 ≤ ptr && ptr+y < 65536 && value < 256 then
        [t.lda (some value)] else []
  | 0xa9 => [t.lda (some b)]
  | 0xa5 | 0xb5 => [t.lda none]
  | 0xad => [u.lda none]
  | 0xc8 => [v.ldy (s.y.map fun y => (y+1)%256)]
  | 0x88 => [v.ldy (s.y.map fun y => (y+255)%256)]
  | 0xc9 => [t.compare b]
  | 0xe0 | 0xd5 => [{t with zero := none, carry := none}]
  | 0xcd => [{u with zero := none, carry := none}]
  | 0x29 => [t.lda (s.a.map (· &&& b))]
  | 0x0a => [{v.lda (s.a.map fun x => (2*x)%256) with carry := s.a.map (· ≥ 128)}]
  | 0x4a => [{v.lda (s.a.map (· / 2)) with carry := s.a.map (fun x => x%2 == 1)}]
  | 0x18 => [{v with carry := some false}]
  | 0x69 | 0xf5 => [{t.lda none with carry := none}]
  | 0xed => [{u.lda none with carry := none}]
  | 0x85 => if b == 6 || b == 7 then [t] else []
  | 0x95 => if [0x6e,0x87,0xb6,0xcf].contains b then [t] else []
  | 0x8d => if [0x73a,0x750,0x751].contains a then [u] else []
  | 0xee => if a == 0x73a || a == 0x73b then [{u with zero := none}] else []
  | 0x90 => branch s b (s.carry.map (!·))
  | 0xb0 => branch s b s.carry
  | 0xd0 => branch s b (s.zero.map (!·))
  | 0xf0 => branch s b s.zero
  | 0x4c => [{s with pc := a}]
  | _ => []

/-- Keep relative branches away from address wrap and require
a byte operand for immediate instructions. -/
def step (r : ROM) (ptr i : Nat) (s : State) : List State :=
  if 0xc144 ≤ s.pc ∧ s.pc < 0xc25e ∧ r (s.pc+1) < 256 then
    stepCore r ptr i s
  else []

abbrev Record := Option (Nat × Bool)

def stop (p : Nat) := [0xc163,0xc216,0xc19f,0xc208,0xc71b,0xc24d,0xc25b,0xc25e].contains p

def matchesRecord (item : Record) (s : State) : Bool :=
  match s.pc with
  | 0xc216 => true
  | 0xc163 => item.isSome
  | 0xc24d => item == some (3,false)
  | 0xc19f | 0xc25e => item == some (2,false) || item == some (2,true)
  | 0xc71b => item == some (2,false) && s.a.any (fun a => 55 ≤ a && a < 63)
  | 0xc208 => s.a.any (fun a => EnemyInit.ids.contains a && item == some (2,a == 52))
  | _ => false

inductive Path (r : ROM) (ptr i : Nat) : State → State → Prop where
  | done : stop s.pc = true → Path r ptr i s s
  | more : stop s.pc = false → t ∈ step r ptr i s → Path r ptr i t u → Path r ptr i s u

def verify (r : ROM) (ptr i : Nat) (item : Record) : Nat → State → Bool
  | 0, _ => false
  | fuel+1,s =>
    if stop s.pc then matchesRecord item s else
    let xs := step r ptr i s
    !xs.isEmpty && xs.all (verify r ptr i item fuel)

theorem sound (ok : verify r ptr i item fuel s = true) (path : Path r ptr i s t) :
    matchesRecord item t = true := by
  induction path generalizing fuel with
  | done endAt => cases fuel <;> simp_all [verify]
  | more go mem _ ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      simp only [verify,go,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,List.all_eq_true] at ok
      exact ih (ok.2 _ mem)

/-- A failed check gives a zero stride. This fails WarpRecord.checked
even at a terminator. -/
def reader (r : ROM) (ptr : Nat) (raw : WarpRecord.Reader) : WarpRecord.Reader :=
  fun i => if verify r ptr i (raw i) 96 start then raw i else some (0,false)

theorem verified {raw : WarpRecord.Reader}
    (ok : WarpRecord.checked (reader r ptr raw) i bytes = true) :
    verify r ptr i (raw i) 96 start = true := by
  by_cases h : verify r ptr i (raw i) 96 start = true
  · exact h
  have bad : reader r ptr raw i = some (0,false) := by simp [reader,h]
  rcases WarpRecord.decode ok bad with
    ⟨_,_,_,_,_,_,a,_⟩ | ⟨_,_,_,_,_,_,a,_⟩ <;> contradiction

theorem classify {raw : WarpRecord.Reader}
    (ok : WarpRecord.checked (reader r ptr raw) i bytes = true)
    (path : Path r ptr i start t) :
    reader r ptr raw i = raw i ∧ matchesRecord (reader r ptr raw i) t = true := by
  have h := verified ok
  have eq : reader r ptr raw i = raw i := by simp [reader,h]
  exact ⟨eq,eq.symm ▸ sound h path⟩

theorem reaches (ok : verify r ptr i item fuel s = true) :
    ∃ t, Path r ptr i s t := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ k ih =>
    by_cases done : stop s.pc = true
    · exact ⟨s,.done done⟩
    simp [verify,done] at ok
    cases h : step r ptr i s with
    | nil => simp [h] at ok
    | cons t rest =>
      have mem : t ∈ step r ptr i s := by simp [h]
      obtain ⟨last,path⟩ := ih (ok.2 t mem)
      exact ⟨last,.more (by simpa using done) mem path⟩

theorem atCursor {raw : WarpRecord.Reader}
    (cert : WarpRecord.checked (reader r ptr raw) 0 stream = true)
    (safe : WarpCursor.Safe rom base) (short : stream.length < 256)
    (prev : WarpCursor.Trace rom base (reader r ptr raw) room w col edge f i live n v) :
    (∃ t, Path r ptr i start t) ∧
    ∀ t, Path r ptr i start t → matchesRecord (reader r ptr raw i) t = true := by
  have ok := (WarpCursor.project cert safe short prev).2.1
  refine ⟨?_,fun _ path => (classify ok path).2⟩
  exact reaches (verified ok)

/-- Feed transfer and page/skip exits back to the trace. At the
other exits recover the input class for ordinaryStep or the
full trigger initialisation. -/
theorem handoff {read : WarpRecord.Reader}
    (prev : WarpCursor.Trace rom base read room w col edge f i live n v)
    (ok : matchesRecord (read i) t = true) :
    t.pc ≠ 0xc25b ∧
    (t.pc = 0xc24d → WarpCursor.Trace rom base read room w col edge f ((i+3)%256) live n v) ∧
    (t.pc = 0xc19f ∨ t.pc = 0xc25e →
      WarpCursor.Trace rom base read room w col edge f ((i+2)%256) live n v) ∧
    (t.pc = 0xc71b ∨ (t.pc = 0xc208 ∧ t.a ≠ some 52) → read i = some (2,false)) ∧
    (t.pc = 0xc208 → t.a = some 52 → read i = some (2,true)) := by
  have single (p : t.pc = 0xc208) : ∃ a, t.a = some a ∧ read i = some (2,a == 52) := by
    cases h : t.a with
    | none => simp [matchesRecord,p,h] at ok
    | some a =>
      simp [matchesRecord,p,h] at ok
      exact ⟨a,rfl,ok.2⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p
    simp [matchesRecord,p] at ok
  · intro p
    simp [matchesRecord,p] at ok
    exact .consume prev ok none (by simp)
  · intro p
    have both : read i = some (2,false) ∨ read i = some (2,true) := by
      rcases p with h|h <;> simpa [matchesRecord,h] using ok
    rcases both with h|h <;> exact .consume prev h none (by simp)
  · rintro (p|⟨p,ne⟩)
    · simp [matchesRecord,p] at ok
      exact ok.1
    obtain ⟨a,ha,eq⟩ := single p
    have diff : a ≠ 52 := by simpa [ha] using ne
    simpa only [show (a == 52) = false by simpa using diff] using eq
  intro p a
  simp [matchesRecord,p,a,EnemyInit.ids] at ok
  exact ok

/-- Keep each kernel computation local to one record. The joins
recheck the stride and trigger bit against the actual stream. -/
theorem pair {read : WarpRecord.Reader} {a b i : Nat} {rest : List Nat}
    (bytes : a ≠ 255 ∧ a%16 ≠ 14)
    (h : read i = some (2,b%64 == 52))
    (tail : WarpRecord.checked read (i+2) rest = true) :
    WarpRecord.checked read i (a::b::rest) = true := by
  cases rest <;> simp [WarpRecord.checked,bytes.1,bytes.2,h] at tail ⊢ <;> assumption

theorem transfer {read : WarpRecord.Reader} {a b c i : Nat} {rest : List Nat}
    (bytes : a ≠ 255 ∧ a%16 = 14)
    (h : read i = some (3,false))
    (tail : WarpRecord.checked read (i+3) rest = true) :
    WarpRecord.checked read i (a::b::c::rest) = true := by
  simp [WarpRecord.checked,bytes.1,bytes.2,h,tail]

theorem terminator {read : WarpRecord.Reader} {i : Nat} (h : read i = none) :
    WarpRecord.checked read i [255] = true := by simp [WarpRecord.checked,h]

end Speedrun.Warps.EnemyHead
#print axioms Speedrun.Warps.EnemyHead.classify
#print axioms Speedrun.Warps.EnemyHead.atCursor
#print axioms Speedrun.Warps.EnemyHead.handoff
