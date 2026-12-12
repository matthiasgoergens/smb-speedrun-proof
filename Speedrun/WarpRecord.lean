import Speedrun.Selector

namespace Speedrun.Warps.WarpRecord
open Speedrun.Selector

/-- At a byte offset return the advance and whether the ID field can
supply a Warp Zone trigger. Only a confirmed terminator returns none. A zero stride fails certification. -/
abbrev Reader := Nat → Option (Nat × Bool)

def input (ptr i : Nat) : CPU :=
  ⟨fun a => if a = 0xe9 then BitVec.ofNat 8 ptr
            else if a = 0xea then BitVec.ofNat 8 (ptr/256)
            else if a = 0x739 then BitVec.ofNat 8 i else 0,
    0, 0, false, false, false⟩

/-- Run the terminator test and the skip routine, which discards a
record based on its row. For pairs only, run the ID load and mask.
Grant a spawn even when the slot, page and difficulty gates forbid it. -/
def scan (rom : ROM) (ptr : Nat) : Reader := fun i =>
  let s := input ptr i
  let next := fun k => check rom (fun m => m 0x739 == BitVec.ofNat 8 (i+k)) 13 0xc250 s
  if run rom (.before 0xc150) (fun _ => true) 5 0xc144 s then
    if next 2 then
      let id := fun test => execute rom (.before 0xc1f5) (fun t => test t.a)
        3 0xc1f1 (s.ldy (BitVec.ofNat 8 (i+1))) 0 []
      if id (· == 52) then some (2,true)
      else if id (· != 52) then some (2,false)
      else some (0,false)
    else if next 3 then some (3,false) else some (0,false)
  else if run rom (.before 0xc216) (fun _ => true) 6 0xc144 s then none
  else some (0,false)

/-- The certificate must cover the terminator. Neither a truncated
transfer nor a failed decode in the middle can discharge it. -/
def checked (read : Reader) (i : Nat) : List Nat → Bool
  | [a] => a == 255 && (read i).isNone
  | a::b::rest =>
    if a = 255 then false
    else if a%16 = 14 then
      match rest with
      | [] => false
      | _::tail => read i == some (3,false) && checked read (i+3) tail
    else read i == some (2,b%64 == 52) && checked read (i+2) rest
  | _ => false

theorem decode {read : Reader} {id : Bool} (ok : checked read i bytes = true) (h : read i = some (k,id)) :
    (∃ a b tail, bytes = a::b::tail ∧ a ≠ 255 ∧ a%16 ≠ 14 ∧
      k = 2 ∧ id = (b%64 == 52) ∧ checked read (i+2) tail = true) ∨
    (∃ a b c tail, bytes = a::b::c::tail ∧ a%16 = 14 ∧
      k = 3 ∧ id = false ∧ checked read (i+3) tail = true) := by
  cases bytes with
  | nil => simp [checked] at ok
  | cons a rest =>
    cases rest with
    | nil =>
      simp [checked,h] at ok
    | cons b rest =>
      by_cases data : a = 255
      · cases rest <;> simp [checked,data] at ok
      by_cases row : a%16 = 14
      · cases rest with
        | nil => simp [checked,data,row] at ok
        | cons c tail =>
          simp [checked,data,row,h] at ok
          exact .inr ⟨a,b,c,tail,rfl,row,ok.1.1,ok.1.2,ok.2⟩
      · refine .inl ⟨a,b,rest,rfl,data,row,?_⟩
        cases rest <;> simp [checked,data,row,h,and_assoc] at ok ⊢ <;> assumption

example : checked (fun _ => some (2,true)) 0 [14,52,0,255] = false := by decide
example : checked (fun _ => none) 0 [7,52,255] = false := by decide

end Speedrun.Warps.WarpRecord
#print axioms Speedrun.Warps.WarpRecord.decode
