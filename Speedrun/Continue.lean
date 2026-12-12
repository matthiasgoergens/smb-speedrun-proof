import Speedrun.WorldStore

namespace Speedrun.Warps.Continue
open Speedrun.Selector WorldStore

/-- Three world bytes. Each has a history of ordinary and pipe
advances that need not be consecutive in real time. -/
structure Slots (α : Type) where
  player : α
  other : α
  saved : α
  deriving DecidableEq

def read (m : RAM) : Slots Byte := ⟨m 0x75f,m 0x766,m 0x7fd⟩

def fill (s : CPU) (v : Slots Byte) :=
  ((s.store 0x75f v.player).store 0x766 v.other).store 0x7fd v.saved

inductive Op where
  | save
  | swap
  | resume

def exchange (s : CPU) := s.ram 0x77a != 0 && !(s.ram 0x761).msb

def copy (op : Op) (s : CPU) (v : Slots α) : Slots α :=
  match op with
  | .save => ⟨v.player,v.other,v.player⟩
  | .swap => if exchange s then ⟨v.other,v.player,v.saved⟩ else v
  | .resume => ⟨v.saved,v.saved,v.saved⟩

/-- For continue start at the load of the saved world. Treat the
subroutine call as a transfer and check its target and return. -/
def executeOp (rom : ROM) (op : Op) (s : CPU) (test : Slots Byte → Bool) :=
  match op with
  | .save => check rom (fun m => test (read m)) 8 0x9251 s
  | .swap => check rom (fun m => test (read m)) 67 0x9282 s
  | .resume => execute rom (.call 0x82e3 0x830e)
      (fun u => check rom (fun m => test (read m)) 6 0x830e u) 2 0x82e0 s 0 []

def selectGate (rom : ROM) (s : CPU) :=
  run rom (.before 0x8271) (fun _ => true) 3 0x826c (s.store 0x7fc 0)

structure Code (rom : ROM) : Prop where
  transfer : ∀ op s test, executeOp rom op s test = test (copy op s (read s.ram))
  locked : ∀ s, selectGate rom s = false

structure Account where
  id : Byte
  worlds : List Nat
  scroll : List Nat

def fresh : Account := ⟨0,[],[]⟩
def Account.world (a : Account) := a.id.toNat+1

def Account.advance (a : Account) (b : Byte) (e : Nat) : Account :=
  ⟨b,a.worlds ++ [a.world],a.scroll ++ [e]⟩

def ids (v : Slots Account) : Slots Byte := ⟨v.player.id,v.other.id,v.saved.id⟩

def retag (v : Slots Account) (out : Slots Byte) : Slots Account :=
  ⟨{v.player with id := out.player},{v.other with id := out.other},{v.saved with id := out.saved}⟩

/-- The CPU supplies the actual output bytes. Histories are bookkeeping
only. The two player records may be reset independently of the saved
world. World selection is allowed to do anything if the gate opens. -/
inductive Run (rom : ROM) (step : Nat → Nat → Nat → Prop) : Slots Account → Prop where
  | boot : Run rom step ⟨fresh,fresh,fresh⟩
  | reset (prev : Run rom step v) : Run rom step ⟨fresh,fresh,v.saved⟩
  | clear (prev : Run rom step v) : Run rom step ⟨v.player,v.other,fresh⟩
  | progress (prev : Run rom step v) (b : Byte) (event : step v.player.world (b.toNat+1) e) :
      Run rom step ⟨v.player.advance b e,v.other,v.saved⟩
  | move (prev : Run rom step v) (op : Op) (s : CPU) (out : Slots Byte)
      (cpu : ∀ test, executeOp rom op (fill s (ids v)) test = test out) :
      Run rom step (retag (copy op s v) out)
  | select (prev : Run rom step v) (s : CPU) (gate : selectGate rom s = true) :
      Run rom step any

variable {step : Nat → Nat → Nat → Prop}

def Valid (step : Nat → Nat → Nat → Prop) (a : Account) :=
  ∀ ws es, Log step a.world ws es → Log step 1 (a.worlds ++ ws) (a.scroll ++ es)

theorem start : Valid step fresh := fun _ _ h => h

theorem extend (ok : Valid step a) (event : step a.world (b.toNat+1) e) :
    Valid step (a.advance b e) := by
  intro ws es suffix
  have h := ok _ _ (.via event suffix)
  simpa [Account.advance] using h

private theorem retag_copy (op : Op) (s : CPU) (v : Slots Account) :
    retag (copy op s v) (copy op (fill s (ids v)) (read (fill s (ids v)).ram)) =
    copy op s v := by
  cases op with
  | swap =>
    have same : exchange (fill s (ids v)) = exchange s := rfl
    simp only [copy,same]
    split <;> rfl
  | _ => rfl

theorem valid (code : Code rom) (p : Run rom step v) :
    Valid step v.player ∧ Valid step v.other ∧ Valid step v.saved := by
  induction p with
  | boot => exact ⟨start,start,start⟩
  | reset _ ih => exact ⟨start,start,ih.2.2⟩
  | clear _ ih => exact ⟨ih.1,ih.2.1,start⟩
  | progress _ _ event ih => exact ⟨extend ih.1 event,ih.2⟩
  | select _ s gate _ => rw [code.locked] at gate; contradiction
  | @move v _ op s out cpu ih =>
    have h := cpu (fun x => decide (x = out))
    rw [code.transfer] at h
    simp at h
    subst out
    rw [retag_copy]
    cases op with
    | save => exact ⟨ih.1,ih.2.1,ih.1⟩
    | resume => exact ⟨ih.2.2,ih.2.2,ih.2.2⟩
    | swap =>
      simp only [copy]
      split
      · exact ⟨ih.2.1,ih.1,ih.2.2⟩
      exact ih

def Finish (rom : ROM) (step : Nat → Nat → Nat → Prop) (ws es : List Nat) :=
  ∃ v, Run rom step v ∧ v.player.world = 8 ∧
    ws = v.player.worlds ++ [8] ∧ es = v.player.scroll

theorem project (code : Code rom) (h : Finish rom step ws es) : Log step 1 ws es := by
  obtain ⟨v,p,last,rfl,rfl⟩ := h
  have suffix : Log step v.player.world [8] [] := last.symm ▸ Log.axe
  simpa using (valid code p).1 _ _ suffix

/-- With a verified copy routine every bookkeeping action can actually
be performed in the projection, including repeated saves and restores. -/
theorem move (code : Code rom) (p : Run rom step v) (op : Op) (s : CPU) :
    Run rom step (copy op s v) := by
  have actual := Run.move p op s _ (code.transfer op _)
  rw [retag_copy] at actual
  exact actual

private theorem follow (ok : Sound step) (path : Log step w ws es)
    (p : Run rom step v) (atWorld : v.player.world = w) :
    Finish rom step (v.player.worlds ++ ws) (v.player.scroll ++ es) := by
  induction path generalizing v with
  | axe => exact ⟨v,p,atWorld,rfl,List.append_nil _⟩
  | @via w u e ws es event rest ih =>
    have range : 1 ≤ u ∧ u ≤ 36 := by
      cases (ok event).1 with
      | one h | four h => simp at h; omega
      | _ => decide
    let b := BitVec.ofNat 8 (u-1)
    have val : b.toNat+1 = u := by simp [b]; omega
    have advance := Run.progress (e := e) p b (by rw [val,atWorld]; exact event)
    have h := ih advance val
    simpa [Account.advance,atWorld] using h

theorem iff_log (code : Code rom) (ok : Sound step) :
    Finish rom step ws es ↔ Log step 1 ws es :=
  ⟨project code,fun path => follow ok path .boot rfl⟩

/-- A projected example where both players contribute. The first
player reaches World 4. After saving, resetting and continuing,
the other player takes the second warp. -/
theorem shared (code : Code rom) (one : step 1 4 x) (four : step 4 8 y) :
    Finish rom step [1,4,8] [x,y] := by
  let s : CPU := ⟨fun i => if i = 0x77a then 1 else 0,0,0,false,false,false⟩
  have a := Run.progress (rom := rom) (step := step) (e := x) .boot 3 one
  have b := move code (.reset (move code a .save s)) .resume s
  have c := move code b .swap s
  simp only [copy,show exchange s = true by decide +kernel,↓reduceIte] at c
  exact ⟨_,.progress (e := y) c 7 four,rfl,rfl,rfl⟩

end Speedrun.Warps.Continue
#print axioms Speedrun.Warps.Continue.project
#print axioms Speedrun.Warps.Continue.iff_log
#print axioms Speedrun.Warps.Continue.shared
