import Speedrun.PageGate
import Speedrun.ScrollFrame
import Speedrun.FootEntry

namespace Speedrun.Warps.Skid.ToFeet
open Selector Selector.Background

def view (m : RAM) := (packedY m, verticalSpeed m, m 0xb5)

abbrev Test := Int × Int × Byte → Bool

/-- The sprite code saves Y across the subroutine which computes
the off-screen flags. Track the saved value through the stack. -/
def save (rom : ROM) (s : CPU) (test : Byte → Test) :=
  execute rom (.before 0xf1c1) (fun u ↦
    execute rom (.call 0xf1c2 0xf1d7) (fun t ↦ test u.a (view t.ram))
      2 0xf1c1 u 0 []) 6 0xf180 s 0 []

def restore (rom : ROM) (s : CPU) (saved : Byte) (test : Test) :=
  execute rom .rts (fun t ↦ test (view t.ram)) 14 0xf1c5 s 0 [saved]

def relative (rom : ROM) (s : CPU) (test : Test) :=
  execute rom (.call 0xf142 0xf171) (fun t ↦
    execute rom .rts (fun u ↦
      execute rom .rts (fun w ↦ test (view w.ram)) 3 0xf145 u 0 [])
      7 0xf171 t 0 []) 4 0xf12a s 0 []

def rising (rom : ROM) (s : CPU) :=
  run rom (.before 0xdccf) (fun _ ↦ true) 3 0xdccb s

def falling (rom : ROM) (s : CPU) (test : Test) :=
  run rom (.before 0xdcf6) (fun m ↦ test (view m)) 3 0xdccb s

structure Blocks (rom : ROM) : Prop where
  push : rom 0xf1c1 = 0x48
  saveY : ∀ s test, save rom s test = test 0 (view s.ram)
  restoreY : ∀ s test, restore rom s 0 test = test (view s.ram)
  rel : ∀ s test, relative rom s test = test (view s.ram)
  up : ∀ s, rising rom s = choose (inv (s.ram 0x9f).msb) false true
  down : ∀ s test, falling rom s test =
    choose (inv (s.ram 0x9f).msb) (test (view s.ram)) false

def stops : List Nat := [0xb15d,0xdd1a,0xdcf6,0xdccb,0xf180,0xf12a]

def flow (rom : ROM) (p : Nat) : Flow :=
  if stops.contains p then .unknown else
  if Scroll.reset rom p then .edges [(.store 0x57,p+4)]
  else Scroll.instruction rom p

/-- Allow both ordinary branch outcomes, arbitrary written bytes,
and prefixes ending inside a callee. A rising head hit may change
the entire vertical state. -/
inductive Path (rom : ROM) : Nat → RAM → RAM → Prop where
  | atGate : Path rom 0xdc86 m m
  | feet : Path rom 0xdcf6 m m
  | done : flow rom p = .ret → Path rom p m m
  | pass : flow rom p = .edges xs → (.pass,q) ∈ xs →
      Path rom q m n → Path rom p m n
  | store : flow rom p = .edges xs → (.store a,q) ∈ xs → k ≤ Scroll.width rom p →
      Path rom q (write m ((a+k)%2048) b) n → Path rom p m n
  | enter : flow rom p = .edges xs → (.call a,q) ∈ xs →
      Path rom a m n → Path rom p m n
  | call : flow rom p = .edges xs → (.call a,q) ∈ xs →
      Path rom a m t → Path rom q t n → Path rom p m n
  | sprite (s u : CPU) (b : Byte) :
      save rom s (fun k z ↦ decide (k = b ∧ z = view m)) = true →
      Path rom 0xf1d7 m u.ram →
      restore rom u b (fun z ↦ decide (z = view n)) = true → Path rom 0xf180 s.ram n
  | rel (s : CPU) : relative rom s (fun z ↦ decide (z = view n)) = true →
      Path rom 0xf12a s.ram n
  | up (s : CPU) : rising rom s = true → Path rom 0xdccb s.ram n
  | down (s : CPU) : falling rom s (fun z ↦ decide (z = view n)) = true →
      Path rom 0xdccb s.ram n

def safe (addr width : Nat) :=
  decide (addr + width < 2048) &&
    [0xce,0x416,0x9f,0x433,0xb5].all (fun i ↦ decide (i < addr ∨ addr+width < i))

def edge (rom : ROM) (pcs : List Nat) (p : Nat) (e : Event × Nat) :=
  pcs.contains e.2 && match e.1 with
  | .pass => true
  | .call a => pcs.contains a
  | .store a => safe a (Scroll.width rom p)
  | .transfer _ => false

def valid (rom : ROM) (pcs : List Nat) (p : Nat) :=
  match flow rom p with
  | .edges xs => xs.all (edge rom pcs p)
  | .ret => true
  | .unknown => stops.contains p

def Code (rom : ROM) :=
  Blocks rom ∧ ∃ pcs : List Nat, 0xb12e ∈ pcs ∧ 0xf1d7 ∈ pcs ∧ pcs.all (valid rom pcs) = true

private theorem keep (m : RAM) (b : Byte) (index : k ≤ width) (ok : safe a width = true) :
    view (write m ((a+k)%2048) b) = view m := by
  simp [safe] at ok
  have eq (i : Nat) (h : i < a ∨ a+width < i) : i ≠ (a+k)%2048 := by omega
  simp only [view,packedY,verticalSpeed,write,ite_eq_right (eq _ ok.2.1),
    ite_eq_right (eq _ ok.2.2.1),ite_eq_right (eq _ ok.2.2.2.1),ite_eq_right (eq _ ok.2.2.2.2.1),
    ite_eq_right (eq _ ok.2.2.2.2.2)]

theorem Path.preserve (code : Code rom) (path : Path rom 0xb12e m n)
    (down : 0 ≤ verticalSpeed m) : view m = view n := by
  obtain ⟨blocks,pcs,start,helper,check⟩ := code
  have next {p xs e q} (hp : p ∈ pcs) (f : flow rom p = .edges xs) (mem : (e,q) ∈ xs) :
      edge rom pcs p (e,q) = true := by
    have := List.all_eq_true.mp check p hp
    simp only [valid,f] at this
    exact List.all_eq_true.mp this _ mem
  suffices ∀ p m n, Path rom p m n → p ∈ pcs → 0 ≤ (view m).2.1 → view m = view n by
    exact this _ _ _ path start down
  intro p r t trace
  induction trace with
  | atGate | feet | done => intros; rfl
  | pass f mem _ ih =>
    intro hp
    have h := next hp f mem
    simp [edge] at h
    exact ih h
  | store f mem idx _ ih =>
    intro hp d
    have h := next hp f mem
    simp only [edge,Bool.and_eq_true,List.contains_iff_mem] at h
    rw [keep _ _ idx h.2] at ih
    exact ih h.1 d
  | enter f mem _ ih =>
    intro hp
    have h := next hp f mem
    simp [edge] at h
    exact ih h.2
  | call f mem _ _ first last =>
    intro hp d
    have h := next hp f mem
    simp [edge] at h
    have eq := first h.2 d
    exact eq.trans (last h.1 (eq ▸ d))
  | sprite s u b saveY _ restoreY ih =>
    intro _ d
    rw [blocks.saveY] at saveY
    obtain ⟨rfl,eq⟩ := of_decide_eq_true saveY
    rw [blocks.restoreY] at restoreY
    exact eq.trans ((ih helper (eq ▸ d)).trans (of_decide_eq_true restoreY))
  | rel s h =>
    intros
    rw [blocks.rel] at h
    exact of_decide_eq_true h
  | up s h =>
    intro _ d
    have sign (u : Byte) : 0 ≤ NES.signedByte u.toFin → u.msb = false := by
      revert u
      decide +kernel
    change 0 ≤ verticalSpeed s.ram at d
    unfold verticalSpeed at d
    have := sign (s.ram 0x9f) (by omega)
    simp [blocks.up,choose,inv,this] at h
  | down s h =>
    intros
    rw [blocks.down] at h
    unfold choose at h
    split at h
    · exact of_decide_eq_true h
    contradiction

/-- Supply the page link from the end of gravity to the collision
gate using the same prefix grammar as the foot projection. -/
theorem pageStep (code : Code rom) (s t : CPU) (m : RAM)
    (page : s.ram 0xb5 ≠ 0)
    (position : PageGate.pageCall rom s (fun p ↦ p == m 0xb5) = true)
    (motion : gravityCall rom s (fun p f u r ↦ decide
      (256*p.toNat + (f.toNat : Int) = packedY m ∧
       256*NES.signedByte u.toFin + (r.toNat : Int) = verticalSpeed m)) = true)
    (prefixPath : Path rom 0xb12e m t.ram)
    (down : 0 ≤ verticalSpeed m) (hit : PageGate.gate rom t = true) :
    PageGate.Step rom (packedY s.ram) (verticalSpeed s.ram)
      (packedY m) (verticalSpeed m) (s.ram 0x709).toNat := by
  have link : m 0xb5 = t.ram 0xb5 :=
    congrArg (fun r ↦ r.2.2) (prefixPath.preserve code down)
  exact ⟨s,t,rfl,rfl,rfl,motion,page,by rwa [← link],hit⟩

#print axioms pageStep
#print axioms Path.preserve
end Speedrun.Warps.Skid.ToFeet
