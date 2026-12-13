import Speedrun.RapidGate

namespace Speedrun.Warps.Skid.FootRoute
open Selector Background

/-- End direct foot processing on the spring, side, landing,
coin and axe exits. Model the sign and offset gates as two
short runs of the instruction interpreter. -/
def flow (rom : ROM) (p : Nat) : Flow :=
  if [0xdd5a,0xdd5e,0xdd44,0xde05,0xde0e,0xdf4b].contains p then .unknown
  else if p = 0xdd20 then .edges [(.pass,0xdd26)]
  else if p = 0xdd37 then .edges [(.pass,0xdd3d)]
  else decode rom p

def sign (rom : ROM) (m : RAM) :=
  ∃ s : CPU, s.ram = m ∧ execute rom (.before 0xdd26) (fun _ ↦ true) 4 0xdd20 s 0 [] = true

def depth (rom : ROM) (m : RAM) :=
  ∃ s : CPU, s.ram = m ∧ execute rom (.before 0xdd3d) (fun _ ↦ true) 4 0xdd37 s 1 [] = true

/-- Both successors of every other branch are possible. Subroutines
must reach an RTS. Store values and incoming flags are arbitrary. -/
inductive Path (rom : ROM) : Nat → RAM → Nat → RAM → Prop where
  | done : Path rom p m p m
  | pass : flow rom p = .edges xs → (.pass,q) ∈ xs →
      (p = 0xdd20 → sign rom m) → (p = 0xdd37 → depth rom m) →
      Path rom q m r z → Path rom p m r z
  | store : flow rom p = .edges xs → (.store a,q) ∈ xs →
      Path rom q (write m (a%2048) b) r z → Path rom p m r z
  | call : flow rom p = .edges xs → (.call a,q) ∈ xs →
      Path rom a m t n → flow rom t = .ret → Path rom q n r z → Path rom p m r z

def stage (p : Nat) : Nat :=
  if p = 0xdf4b ∨ (0xdd3d ≤ p ∧ p ≤ 0xdd41) then 2
  else if 0xdd26 ≤ p ∧ p ≤ 0xdd37 then 1 else 0

def cells : List Nat := [4, 0xce, 0x416, 0x9f, 0x433, 0x1d]

def edge (pcs : List Nat) (p : Nat) (e : Event × Nat) :=
  pcs.contains e.2 && match e.1 with
    | .pass => decide (stage e.2 ≤ stage p ∨
        (p = 0xdd20 ∧ stage e.2 ≤ 1) ∨ (p = 0xdd37 ∧ stage e.2 ≤ 2))
    | .store a => decide (stage e.2 ≤ stage p) && !cells.contains (a%2048)
    | .call a => decide (stage e.2 ≤ stage p) && pcs.contains a && decide (stage a = 0)
    | .transfer _ => false

def valid (rom : ROM) (pcs : List Nat) (p : Nat) :=
  match flow rom p with
  | .edges xs => xs.all (edge pcs p)
  | .ret => true
  | .unknown => [0xdd5a,0xdd5e,0xdd44,0xde05,0xde0e,0xdf4b].contains p

def Code (rom : ROM) :=
  ∃ pcs : List Nat, 0xdd0a ∈ pcs ∧ pcs.all (valid rom pcs) = true

def Same (m n : RAM) := ∀ a ∈ cells, m a = n a

structure Seen (rom : ROM) (p : Nat) (m : RAM) : Prop where
  down : 1 ≤ stage p → FootPass rom (verticalSpeed m)
  offset : 2 ≤ stage p → ∃ n, n 4 = m 4 ∧ depth rom n

theorem Seen.move (h : Seen rom p m) (same : Same m n) (le : stage q ≤ stage p) :
    Seen rom q n := by
  have eq : verticalSpeed m = verticalSpeed n := by
    simp only [verticalSpeed,same 0x9f (by decide),same 0x433 (by decide)]
  refine ⟨fun high ↦ eq ▸ h.down (by omega),fun high ↦ ?_⟩
  obtain ⟨u,e,ok⟩ := h.offset (by omega)
  exact ⟨u,e.trans (same 4 (by decide)),ok⟩

theorem Path.keep {pcs : List Nat} (path : Path rom p m r z) (check : pcs.all (valid rom pcs) = true)
    (entry : p ∈ pcs) (seen : Seen rom p m) : Same m z ∧ Seen rom r z := by
  have next {p xs e q} (hp : p ∈ pcs) (f : flow rom p = .edges xs) (mem : (e,q) ∈ xs) :
      edge pcs p (e,q) = true := by
    have := List.all_eq_true.mp check p hp
    simp only [valid,f] at this
    exact List.all_eq_true.mp this _ mem
  induction path with
  | done => exact ⟨fun _ _ ↦ rfl,seen⟩
  | @pass p xs q m r z f mem test band _ ih =>
    have ok := next entry f mem
    simp only [edge,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at ok
    apply ih ok.1
    rcases ok.2 with le | ⟨rfl,le⟩ | ⟨rfl,le⟩
    · exact seen.move (fun _ _ ↦ rfl) le
    · obtain ⟨s,rfl,h⟩ := test rfl
      exact ⟨fun _ ↦ ⟨s,rfl,h⟩,by omega⟩
    · exact ⟨fun _ ↦ seen.down (by decide),fun _ ↦ ⟨m,rfl,band rfl⟩⟩
  | @store p xs q m a b r z f mem _ ih =>
    have ok := next entry f mem
    simp [edge] at ok
    have same : Same m (write m (a%2048) b) := by
      intro i hi
      have ne : i ≠ a%2048 := by intro h; subst i; exact ok.2.2 hi
      simp [write,ne]
    obtain ⟨eq,last⟩ := ih ok.1 (seen.move same ok.2.1)
    exact ⟨fun i hi ↦ (same i hi).trans (eq i hi),last⟩
  | call f mem _ _ _ body tail =>
    have ok := next entry f mem
    simp [edge] at ok
    obtain ⟨eq,_⟩ := body ok.2.1.2 (seen.move (fun _ _ ↦ rfl) (by omega))
    obtain ⟨same,last⟩ := tail ok.1 (seen.move eq ok.2.1.1)
    exact ⟨fun i hi ↦ (eq i hi).trans (same i hi),last⟩

/-- A returned foot probe leaves only its low nibble in scratch
RAM. The saved zero selects the vertical coordinate. -/
def Suffix (rom : ROM) :=
  ∀ (s : CPU) (test : RAM → Bool),
    execute rom (.rtsX 0) (fun t ↦ test t.ram) 8 0xe421 s 0 [0] =
      choose (inv (equal 0 0))
        (test (s.store 4 (mask (s.ram 0x86) 15)).ram)
        (test (s.store 4 (mask (s.ram 0xce) 15)).ram)

/-- Project the state at the last probe through the wall return.
The caller supplies no intermediate speed or offset equalities. -/
def Trace (rom : ROM) (y v outY outV : Int) :=
  ∃ (s u : CPU) (m : RAM), packedY s.ram = y ∧ verticalSpeed s.ram = v ∧
    (∀ test : RAM → Bool,
      execute rom (.rtsX 0) (fun t ↦ test t.ram) 8 0xe421 s 0 [0] = test m) ∧
    Path rom 0xdd0a m 0xdf4b u.ram ∧
    check rom (fun n ↦ decide (packedY n = outY ∧ verticalSpeed n = outV))
      36 0xdf4b u = true

private theorem wallKeeps (wall : ImpedeBlock rom) (u : CPU)
    (run : check rom (fun n ↦ decide (packedY n = y ∧ verticalSpeed n = v))
      36 0xdf4b u = true) : packedY u.ram = y ∧ verticalSpeed u.ram = v := by
  rw [wall] at run
  simp only [choose] at run
  repeat' split at run
  all_goals exact of_decide_eq_true run

theorem Trace.result (code : Code rom) (suffix : Suffix rom) (wall : ImpedeBlock rom)
    (trace : Trace rom y v outY outV) :
    FootPass rom v ∧ OffsetPass rom y ∧ outY = y ∧ outV = v := by
  obtain ⟨s,u,m,rfl,rfl,returned,path,run⟩ := trace
  obtain ⟨pcs,entry,check⟩ := code
  obtain ⟨same,seen⟩ := path.keep check entry
    ⟨fun h ↦ absurd h (by decide),fun h ↦ absurd h (by decide)⟩
  have eq : (s.store 4 (mask (s.ram 0xce) 15)).ram = m := by
    funext i
    have e := returned (fun n ↦ n i == m i)
    rw [suffix s (fun n ↦ n i == m i)] at e
    simp [choose,equal,inv] at e
    exact e
  have speed : verticalSpeed s.ram = verticalSpeed u.ram := by
    have keep : verticalSpeed m = verticalSpeed u.ram := by
      simp only [verticalSpeed,same 0x9f (by decide),same 0x433 (by decide)]
    rw [← keep,← eq]
    rfl
  have pos : packedY s.ram = packedY u.ram := by
    have keep : packedY m = packedY u.ram := by
      simp only [packedY,same 0xce (by decide),same 0x416 (by decide)]
    rw [← keep,← eq]
    rfl
  obtain ⟨a,off,t,rfl,pass⟩ := seen.offset (by decide)
  obtain ⟨endY,endV⟩ := wallKeeps wall u run
  refine ⟨speed.symm ▸ seen.down (by decide),⟨t,s,?_,?_,pass⟩,endY.symm.trans pos.symm,
    endV.symm.trans speed.symm⟩
  · unfold packedY
    omega
  rw [returned (fun n ↦ n 4 == t.ram 4),same 4 (by decide),off,beq_self_eq_true]

#print axioms Trace.result
end Speedrun.Warps.Skid.FootRoute
