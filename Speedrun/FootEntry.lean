import Speedrun.FootRoute

namespace Speedrun.Warps.Skid.FootRoute
open Selector

abbrev Test := Int → Int → Bool

def observe (test : Test) (s : CPU) := test (packedY s.ram) (verticalSpeed s.ram)

def enter (rom : ROM) (s : CPU) (test : Test) :=
  execute rom (.call 0xdcfe 0xe3e8) (observe test) 5 0xdcf6 s 0 []

def between (rom : ROM) (s : CPU) (test : Test) :=
  go rom 0xdd01 0 0xdd01 0xdfa1 (sub rom 0xdfa1 0
    (execute rom (.call 0xdd07 0xe3e8) (observe test) 4 0xdd04 · 0 [])) s

/-- Record A at the PHA before the address helper. The helper
has its own stack and must return with X zero. -/
def address (rom : ROM) (s : CPU) (test : Byte → Test) :=
  execute rom (.before 0xe3f0) (fun push ↦
    execute rom (.call 0xe408 0x9be1) (fun t ↦
      execute rom (.rtsX 0) (fun u ↦
        execute rom (.before 0xe41b) (observe (test push.a)) 10 0xe40b u 0 [push.a])
        16 0x9be1 t 0 []) 20 0xe3f0 push 0 []) 6 0xe3e8 s 0 []

def readTile (rom : ROM) (s : CPU) (saved : Byte) (test : Test) :=
  execute rom (.before 0xe421) (observe test) 4 0xe41b s 0 [saved]

def EntryCode (rom : ROM) :=
  (∀ s test, enter rom s test =
    choose (ge (s.ram 0xce) 0xcf) false (observe test s)) ∧
  (∀ s test, between rom s test =
    let resume := fun c ↦ choose c false (observe test s)
    choose (equal s.a 0xc2) (resume (ge s.a 0xc2))
      (choose (equal s.a 0xc3) (resume (ge s.a 0xc3)) (resume false))) ∧
  rom 0xe3f0 = 0x48 ∧
  (∀ s test, address rom s test = observe (test 0) s) ∧
  ∀ s saved test, readTile rom s saved test =
    let a := ((s.ram 6).toNat + 256*(s.ram 7).toNat + s.y.toNat)%65536
    if a ≥ 0x8000 then observe test s else if a < 0x800 then observe test s else false

def link (t : CPU) : Test :=
  fun y v ↦ decide (packedY t.ram = y ∧ verticalSpeed t.ram = v)

/-- Forget the tile, flags and registers at the read boundary.
Carry the saved selector and the full vertical state. -/
def Probe (rom : ROM) (s t : CPU) (saved : Byte) :=
  ∃ u, address rom s (fun b y v ↦ decide (b = saved) && link u y v) = true ∧
    readTile rom u saved (link t) = true

theorem Probe.keep (code : EntryCode rom) (probe : Probe rom s t saved) :
    saved = 0 ∧ packedY t.ram = packedY s.ram ∧ verticalSpeed t.ram = verticalSpeed s.ram := by
  obtain ⟨u,front,back⟩ := probe
  rw [code.2.2.2.1] at front
  rw [code.2.2.2.2] at back
  simp only [observe,link,Bool.and_eq_true,decide_eq_true_eq] at front back
  repeat' split at back
  all_goals simp_all

/-- Two probe calls starting at the ordinary foot entry. Stop at
the second PLA and hand over to the direct foot route. -/
def Pair (rom : ROM) (s t : CPU) (saved : Byte) :=
  ∃ l t₁ u r b, enter rom s (link l) = true ∧ Probe rom l t₁ b ∧
    (∀ test : RAM → Bool,
      execute rom (.rtsX 0) (fun w ↦ test w.ram) 8 0xe421 t₁ 0 [b] = test u.ram) ∧
    between rom u (link r) = true ∧ Probe rom r t saved

theorem Pair.keep (code : EntryCode rom) (suffix : Suffix rom) (pair : Pair rom s t saved) :
    saved = 0 ∧ packedY t.ram = packedY s.ram ∧ verticalSpeed t.ram = verticalSpeed s.ram := by
  obtain ⟨l,t₁,u,r,b,start,left,ret,middle,right⟩ := pair
  obtain ⟨rfl,first⟩ := left.keep code
  have returned : packedY u.ram = packedY t₁.ram ∧ verticalSpeed u.ram = verticalSpeed t₁.ram := by
    let test : RAM → Bool := fun m ↦ decide
      (packedY m = packedY t₁.ram ∧ verticalSpeed m = verticalSpeed t₁.ram)
    apply of_decide_eq_true
    change test u.ram = true
    rw [← ret test,suffix]
    simp [choose,inv,equal,test,packedY,verticalSpeed,CPU.store]
  have last := right.keep code
  rw [code.1] at start
  rw [code.2.1] at middle
  simp only [choose,observe,link] at start middle
  have step : packedY r.ram = packedY u.ram ∧ verticalSpeed r.ram = verticalSpeed u.ram := by
    repeat' split at middle
    all_goals first | contradiction | exact of_decide_eq_true middle
  split at start
  · contradiction
  have := of_decide_eq_true start
  exact ⟨last.1,by omega,by omega⟩

/-- A complete direct foot observation from $DCF6 to the return
from ImpedePlayerMove. No equality of input and output is assumed. -/
def Passage (rom : ROM) (y v z w : Int) :=
  ∃ s t u : CPU, ∃ (saved : Byte) (m : RAM),
    packedY s.ram = y ∧ verticalSpeed s.ram = v ∧ Pair rom s t saved ∧
    (∀ test : RAM → Bool,
      execute rom (.rtsX 0) (fun a ↦ test a.ram) 8 0xe421 t 0 [saved] = test m) ∧
    Path rom 0xdd0a m 0xdf4b u.ram ∧
    check rom (fun n ↦ decide (packedY n = z ∧ verticalSpeed n = w)) 36 0xdf4b u = true

theorem Passage.result (entry : EntryCode rom) (code : Code rom) (suffix : Suffix rom)
    (wall : ImpedeBlock rom) (path : Passage rom y v z w) :
    FootPass rom v ∧ OffsetPass rom y ∧ z = y ∧ w = v := by
  obtain ⟨s,t,u,b,m,rfl,rfl,pair,returned,route,exit⟩ := path
  obtain ⟨rfl,pos,speed⟩ := pair.keep entry suffix
  exact Trace.result code suffix wall ⟨t,u,m,pos,speed,returned,route,exit⟩

/-- The upper bound for non-wrapping integration follows from
the branch at $DCFC. It need not be supplied by the caller. -/
theorem Passage.height (code : EntryCode rom) (path : Passage rom y v z w) :
    y < 207*256 := by
  obtain ⟨s,_,_,_,_,rfl,_,⟨_,_,_,_,_,start,_⟩,_⟩ := path
  rw [code.1] at start
  have ok (u : Byte) : ge u 0xcf ≠ true → u.toNat < 207 := by
    revert u
    decide +kernel
  unfold choose at start
  split at start
  · contradiction
  rename_i pass
  have := ok _ pass
  unfold packedY
  omega

#print axioms Passage.height
#print axioms Passage.result
#print axioms Pair.keep
end Speedrun.Warps.Skid.FootRoute
