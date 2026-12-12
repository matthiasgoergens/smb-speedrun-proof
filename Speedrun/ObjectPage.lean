import Speedrun.WorldThree

namespace Speedrun.Warps.ObjectPage

/-- The page latch at $072B survives rereads until the cursor advances.
Only its zero test matters. -/
def prepare (a b p : Nat) (latched : Bool) : Nat × Bool :=
  if latched then (p,true)
  else if 128 ≤ b then ((p+1)%256,true)
  else if a%16 = 13 ∧ b < 64 then (b%32,true)
  else (p,false)

theorem stable (a b p : Nat) (l : Bool) :
    prepare a b (prepare a b p l).1 (prepare a b p l).2 = prepare a b p l := by
  cases l <;> by_cases hi : 128 ≤ b <;> by_cases sel : a%16 = 13 ∧ b < 64 <;>
    simp [prepare,hi,sel]

/-- Any positive number of visits since loading the pair. -/
inductive Visits (a b p : Nat) : Nat × Bool → Prop where
  | first : Visits a b p (prepare a b p false)
  | again (prev : Visits a b p v) : Visits a b p (prepare a b v.1 v.2)

theorem Visits.unique (h : Visits a b p v) : v = prepare a b p false := by
  induction h with
  | first => rfl
  | again _ ih => rw [ih,stable]

/-- Follow two-byte records from a fresh cursor. Allow consumption
without rendering, including skips while catching up after a warp.
The outputs are the relative byte offset and the live object page. -/
inductive Find (code : Nat) : List Nat → Nat → Nat → Nat → Prop where
  | here (live : a ≠ 253) (row : a%16 = 13) (matchCode : b%128 = code)
      (reads : Visits a b p v) : Find code (a::b::rest) p 0 v.1
  | later (live : a ≠ 253) (reads : Visits a b p v)
      (tail : Find code rest v.1 off result) :
      Find code (a::b::rest) p (off+2) result

def locations (code : Nat) : List Nat → Nat → Nat → List (Nat × Nat)
  | a::b::rest, page, cursor =>
    if a = 253 then [] else
    let next := (prepare a b page false).1
    let tail := locations code rest next (cursor+2)
    if a%16 = 13 ∧ b%128 = code then (cursor,next)::tail else tail
  | _, _, _ => []

theorem Find.sound (h : Find code data p off result) (start : Nat) :
    (start+off,result) ∈ locations code data p start := by
  induction h generalizing start with
  | here live row matchCode reads =>
    simp [locations,live,row,matchCode,reads.unique]
  | later live reads _ ih =>
    rw [locations, ite_eq_right live]
    have mem := ih (start+2)
    rw [reads.unique] at mem
    rw [Nat.add_right_comm start 2] at mem
    rw [← Nat.add_assoc]
    dsimp only
    split
    · exact List.mem_cons_of_mem _ mem
    exact mem

theorem Find.exists_of_mem (h : (cursor,result) ∈ locations code data p start) :
    ∃ off, start+off = cursor ∧ Find code data p off result := by
  match data with
  | [] | [_] => simp [locations] at h
  | a::b::rest =>
    rw [locations] at h
    split at h
    · contradiction
    rename_i live
    have step (mem : (cursor,result) ∈ locations code rest (prepare a b p false).1 (start+2)) :
        ∃ off, start+off = cursor ∧ Find code (a::b::rest) p off result := by
      obtain ⟨off,eq,path⟩ := Find.exists_of_mem mem
      exact ⟨off+2,by omega,.later live .first path⟩
    dsimp only at h
    split at h
    · rename_i ok
      rcases List.mem_cons.mp h with eq|mem
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨0,rfl,.here live ok.1 ok.2 .first⟩
      exact step mem
    exact step h
termination_by data.length

end Speedrun.Warps.ObjectPage
#print axioms Speedrun.Warps.ObjectPage.Find.sound
#print axioms Speedrun.Warps.ObjectPage.Find.exists_of_mem
