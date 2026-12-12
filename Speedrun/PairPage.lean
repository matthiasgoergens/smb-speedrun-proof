import Speedrun.ObjectPage

namespace Speedrun.Warps.ObjectPage

/-- Track the prepared page of any two-byte record, including a
vertical pipe. Allow arbitrary positive numbers of latch reads. -/
inductive AtPair : List Nat → Nat → Nat → Nat → Prop where
  | here (live : a ≠ 253) (reads : Visits a b p v) :
      AtPair (a::b::rest) p 0 v.1
  | later (live : a ≠ 253) (reads : Visits a b p v)
      (tail : AtPair rest v.1 off page) :
      AtPair (a::b::rest) p (off+2) page

def pages : List Nat → Nat → Nat → List (Nat × Nat)
  | a::b::rest, p, cursor =>
    if a = 253 then [] else
    let next := (prepare a b p false).1
    (cursor,next)::pages rest next (cursor+2)
  | _, _, _ => []

theorem AtPair.sound (h : AtPair data p off page) (start : Nat) :
    (start+off,page) ∈ pages data p start := by
  induction h generalizing start with
  | here live reads => simp [pages,live,reads.unique]
  | later live reads _ ih =>
    rw [pages,ite_eq_right live]
    have mem := ih (start+2)
    rw [reads.unique] at mem
    rw [Nat.add_right_comm start 2] at mem
    rw [← Nat.add_assoc]
    exact List.mem_cons_of_mem _ mem

theorem AtPair.exists_of_mem (h : (cursor,result) ∈ pages data p start) :
    ∃ off, start+off = cursor ∧ AtPair data p off result := by
  match data with
  | [] | [_] => simp [pages] at h
  | a::b::rest =>
    rw [pages] at h
    split at h
    · contradiction
    rename_i live
    rcases List.mem_cons.mp h with eq|mem
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨0,rfl,.here live .first⟩
    obtain ⟨off,eq,path⟩ := AtPair.exists_of_mem mem
    exact ⟨off+2,by omega,.later live .first path⟩
termination_by data.length

end Speedrun.Warps.ObjectPage
