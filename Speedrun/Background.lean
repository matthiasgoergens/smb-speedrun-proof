import Speedrun.Selector

namespace Speedrun.Selector.Background

/-- Local control flow. Calls return normally and the hardware stack is
intact. Both successors of every conditional branch are possible. -/
inductive Event where
  | pass
  | store (addr : Nat)
  | call (target : Nat)
  | transfer (target : Nat)
  deriving DecidableEq

inductive Flow where
  | ret
  | edges (xs : List (Event × Nat))
  | unknown
  deriving DecidableEq

def decode (r : ROM) (pc : Nat) : Flow :=
  let arg := r (pc+1)
  let addr := arg + 256 * r (pc+2)
  let go := fun dest => Flow.edges [(.pass,dest)]
  match r pc with
  | 0x60 => .ret
  | 0x20 => .edges [(.call addr,pc+3)]
  | 0x4c => go addr
  | 0x10 | 0x30 | 0x90 | 0xb0 | 0xd0 | 0xf0 =>
    .edges [(.pass, pc+2), (.pass, if arg < 128 then pc+2+arg else pc+2+arg-256)]
  | 0x26 | 0x84 | 0x85 | 0x86 | 0xc6 => .edges [(.store arg,pc+2)]
  | 0x8c | 0x8d | 0x8e | 0xee => .edges [(.store addr,pc+3)]
  | 0x0a | 0x18 | 0x2a | 0x38 | 0x48 | 0x4a | 0x68 | 0x6a
  | 0x88 | 0x8a | 0x98 | 0xa8 | 0xaa | 0xc8 | 0xca | 0xe8 => go (pc+1)
  | 0x05 | 0x09 | 0x25 | 0x29 | 0x69 | 0x75 | 0xa0 | 0xa2 | 0xa4
  | 0x49 | 0x65 | 0xa5 | 0xa6 | 0xa9 | 0xb1 | 0xb4 | 0xb5 | 0xc0 | 0xc9 | 0xe9 => go (pc+2)
  | 0x2c | 0x79 | 0xac | 0xad | 0xae | 0xb9 | 0xbc | 0xbd | 0xbe
  | 0xd9 | 0xdd | 0xf9 => go (pc+3)
  | _ => .unknown

def outside (pc : Nat) := pc < 0xdc64 || pc > 0xde02

inductive Path (r : ROM) : Nat → List Event → Prop where
  | leave : outside pc = true → Path r pc [.transfer pc]
  | done : outside pc = false → decode r pc = .ret → Path r pc []
  | step : outside pc = false → decode r pc = .edges xs → (e,q) ∈ xs →
      Path r q es → Path r pc (e::es)

def helpers := [0xe3e9,0xe3e8,0xe3ec,0xdfa1,0xdf8f,0xdf9a,
                0xdebd,0xdec4,0xdee8,0xdedd]

def quiet : Event → Bool
  | .pass => true
  | .store a => ![0x33,0x45,0x57,0x6d,0x86,0x400,0x705,0x700,0x3ee,0x398,0x753,0x300].contains (a % 2048)
  | .call a => (0xbced :: helpers).contains a
  | .transfer _ => false

def terminal (pc : Nat) := [0xde05,0xde0e,0xde2e,0xdf4b].contains pc

/-- Only the final event can be a wall correction or external tail.
The bodies of the explicitly listed helper calls remain obligations. -/
inductive Safe : List Event → Prop where
  | done : Safe []
  | helper : quiet e = true → Safe es → Safe (e::es)
  | wall : Safe [.call 0xdf4b]
  | exit : terminal pc = true → Safe [.transfer pc]

def validEdge (r : ROM) (pcs : List Nat) (edge : Event × Nat) :=
  let (e,q) := edge
  (quiet e && (pcs.contains q || (outside q && terminal q))) ||
    (e == Event.call 0xdf4b && !outside q && decode r q == Flow.ret)

def valid (r : ROM) (pcs : List Nat) (p : Nat) :=
  !outside p && match decode r p with
    | .ret => true
    | .unknown => false
    | .edges xs => xs.all (validEdge r pcs)

def certificate (r : ROM) (pcs : List Nat) :=
  pcs.contains 0xdc64 && pcs.all (valid r pcs)

private theorem last {r : ROM} (inside : outside p = false)
    (ret : decode r p = .ret) (path : Path r p es) : es = [] := by
  cases path <;> simp_all

theorem safeFrom {r : ROM} {pcs : List Nat} (check : certificate r pcs = true)
    (start : pc ∈ pcs) (path : Path r pc es) : Safe es := by
  simp only [certificate,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at check
  suffices ∀ p xs, Path r p xs → p ∈ pcs ∨ (outside p = true ∧ terminal p = true) →
      Safe xs from this _ _ path (.inl start)
  intro p xs run
  induction run with
  | leave out =>
    rintro (mem|⟨_,term⟩)
    · have h := check.2 _ mem
      simp [valid,out] at h
    · exact .exit term
  | done => exact fun _ => .done
  | @step p edges e q rest inside dec edge suffix ih =>
    rintro (mem|⟨out,term⟩)
    · have h := check.2 _ mem
      simp only [valid,dec,Bool.and_eq_true,List.all_eq_true] at h
      have ok := h.2 _ edge
      simp only [validEdge,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
        Bool.not_eq_true',beq_iff_eq] at ok
      rcases ok with ⟨a,b⟩|⟨⟨rfl,ok⟩,ret⟩
      · exact .helper a (ih b)
      · rw [last ok ret suffix]
        exact .wall
    · simp [inside] at out

theorem safe {r : ROM} {pcs : List Nat} (check : certificate r pcs = true)
    (path : Path r 0xdc64 es) : Safe es :=
  safeFrom check (List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp check).1) path

end Speedrun.Selector.Background
