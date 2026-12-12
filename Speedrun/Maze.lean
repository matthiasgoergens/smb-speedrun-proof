import Speedrun.WorldThree
import Speedrun.Selector

namespace Speedrun.Warps.Maze
open Speedrun.Selector WorldThree WarpGate

/-- Grant a failed maze at *any* matching table entry. Only
execute the world comparison of the selected iteration. -/
def matchEntry (rom : ROM) (s : CPU) :=
  run rom (.before 0xc0e3) (fun _ => true) 4 0xc0db (s.store 0x75f 6)

structure Restart where
  offset : Byte
  page : Byte
  latch : Byte
  camera : Byte
  column : Byte
  deriving DecidableEq

def read (m : RAM) : Restart :=
  ⟨m 0x72c,m 0x72a,m 0x72b,m 0x71a,m 0x725⟩

def Rewind (rom : ROM) (s : CPU) (out : Restart) :=
  s.y.toNat < 11 ∧ matchEntry rom s = true ∧
    ∀ test : Restart → Bool, check rom (fun m => test (read m)) 30 0xc08c s = test out

def Code (rom : ROM) (room : StageData) :=
  ∀ s out, Rewind rom s out →
    out.latch = 0 ∧ out.camera = s.ram 0x71a - 4 ∧ out.column = s.ram 0x725 - 4 ∧
    columns 66 (room.objects.drop out.offset.toNat) out.page.toNat = [205]

/-- Advance by whole records, or replace the cursor by the result
of the rewind routine. Page here is the page *before* applying
the next record's page bit. Allow arbitrary repeated failures. -/
inductive Cursor (rom : ROM) (room : StageData) : List Nat → Nat → Prop where
  | load : Cursor rom room room.objects 0
  | consume (prev : Cursor rom room (a::b::rest) page) (live : a ≠ 0xfd) :
      Cursor rom room rest (if 128 ≤ b then (page+1)%256 else
        if a%16 = 13 ∧ b < 64 then b%32 else page)
  | rewind (prev : Cursor rom room rest page) (s : CPU) (result : Rewind rom s out) :
      Cursor rom room (room.objects.drop out.offset.toNat) out.page.toNat

theorem invariant (code : Code rom room) (ok : Match room 66 205)
    (cursor : Cursor rom room rest page) :
    ∀ c ∈ columns 66 rest page, c = 205 := by
  induction cursor with
  | load => simp [ok.1]
  | rewind _ s result _ => simp [(code s _ result).2.2.2]
  | consume _ live ih =>
    intro c mem
    apply ih
    rw [columns,ite_eq_right live]
    dsimp only
    split
    · exact List.mem_cons_of_mem _ mem
    exact mem

/-- An axe record can be used as soon as the parser reaches its
column. A tagged transfer could also give a free exit. -/
def Clear (rom : ROM) (room : StageData) (edge : Nat) :=
  (∃ a b rest page, Cursor rom room (a::b::rest) page ∧
    a ≠ 0xfd ∧ a%16 = 13 ∧ b%128 = 66 ∧
    Parsed edge (16*(if 128 ≤ b then (page+1)%256 else page)+a/16)) ∨
    ∃ dest, (7,dest) ∈ WarpRooms.transfers room.enemies

theorem project (code : Code rom room) (ok : Match room 66 205)
    (h : Clear rom room edge) : ClearFor 7 room 66 edge := by
  rcases h with ⟨a,b,rest,page,cur,live,row,kind,paid⟩ | transfer
  · have high : ¬b < 64 := by omega
    have col := invariant code ok cur _ (by
      rw [columns,ite_eq_right live]
      simp only [row,kind,high,↓reduceIte, and_false]
      exact List.mem_cons_self)
    exact .inl ⟨_,by rw [ok.1]; exact List.mem_singleton.mpr col,paid⟩
  exact .inr transfer

end Speedrun.Warps.Maze
