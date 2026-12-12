import Speedrun.WarpGate
import Speedrun.Lip
import Speedrun.WorldCosts

namespace Speedrun.Warps.Mouth
open WarpGate

/-- Record columns containing enterable vertical pipes. The low
nybble of the first byte is the row, and d3 of a vertical pipe's
second byte distinguishes enterable and decorative pipes. -/
def pipes : List Nat → Nat → List Nat
  | a :: b :: rest, p =>
    if a = 0xfd then [] else
    let page := if 128 ≤ b then (p+1)%256
                else if a%16 = 13 ∧ b < 64 then b%32 else p
    let tail := pipes rest page
    if a%16 < 12 ∧ 120 ≤ b%128 then (16*page+a/16) :: tail else tail
  | _, _ => []

def columns : List Nat := [103,178,182,186]

/-- Project one row of the two alternating pages. A left lip can
survive at any pipe column, even from an earlier page. No assumption
about the other metatiles, or even about where the right lips occur. -/
def Feet (cols : List Nat) (pixel : Nat) :=
  ∃ tile : Nat → Nat,
    (∀ i, tile i = 0x10 → i ∈ cols.map (·%32)) ∧
    tile ((pixel+3)/16%32) = 0x10 ∧ tile ((pixel+12)/16%32) = 0x11

theorem left_pipe (dest : destination v pixel = 4) : pixel%256 < 96 := by
  have hv : v%4 = 0 ∨ v%4 = 1 ∨ v%4 = 2 ∨ v%4 = 3 := by omega
  unfold destination at dest
  split at dest
  · contradiction
  by_cases h : pixel%256 < 96
  · exact h
  simp only [h,↓reduceIte] at dest
  split at dest <;> rcases hv with h|h|h|h <;> rw [h] at dest <;> contradiction

theorem band (feet : Feet columns pixel) (left : pixel%256 < 96) :
    292 ≤ pixel%512 ∧ pixel%512 ≤ 300 := by
  obtain ⟨tile,clean,a,b⟩ := feet
  have col := clean _ a
  have diff : (pixel+3)/16%32 ≠ (pixel+12)/16%32 := by
    intro same
    rw [same,b] at a
    contradiction
  simp [columns] at col
  omega

def Contact (cols : List Nat) (x : Nat) :=
  ∃ s row, Lip.History cols s ∧ row < 13 ∧
    s.ram (Lip.offset ((x+3)/16%32) row) = 16 ∧
    s.ram (Lip.offset ((x+12)/16%32) row) = 17

theorem samples (c : Contact cols x) : Feet cols x := by
  obtain ⟨s,y,h,r,l,b⟩ := c
  refine ⟨fun i => if i < 32 then s.ram (Lip.offset i y) else 0,?_,?_,?_⟩
  · intro i hit
    dsimp only at hit
    split at hit
    · exact Lip.column h (by omega) r hit
    contradiction
  · simpa only [Nat.mod_lt _ (by decide : 0 < 32),↓reduceIte] using l
  · simpa only [Nat.mod_lt _ (by decide : 0 < 32),↓reduceIte] using b

/-- Both the pipe selector and foot probes see the same X. Exclude
reaching another copy of the buffer by charging net movement only. -/
def Entry (n edge x : Nat) :=
  ∃ v, Origin layout 1 edge v ∧ destination v (x/256) = 4 ∧
    Contact columns (x/256) ∧ Travel 640 (x/256-40) n

theorem bounds (e : Entry n edge x) (early : n ≤ 1272) :
    2816 ≤ edge ∧ x < 2861*256 := by
  obtain ⟨v,reg,dest,feet,travel⟩ := e
  have := band (samples feet) (left_pipe dest)
  have := travel_bound travel
  exact ⟨threshold ⟨v,_,reg,dest⟩,by omega⟩

theorem witness (band : 2852 ≤ x/256 ∧ x/256 ≤ 2860)
    (time : 1128 ≤ n) : Entry n 2816 x := by
  refine ⟨4,at_edge,?_,?_,cruise (by omega)⟩
  · have lo : x/256%256 < 96 := by omega
    simp [destination,lo,table]
  · have source (first : Bool) := Lip.Source.pipe (pipes := columns) 178 true first
      (fun _ => by decide)
    refine ⟨_,8,.draw (.draw .clear 8 (by decide) (source true)) 8 (by decide)
      (source false),by decide,?_,?_⟩
    · rw [show (x/256+3)/16%32 = 18 by omega]
      rfl
    · rw [show (x/256+12)/16%32 = 19 by omega]
      rfl

end Speedrun.Warps.Mouth
#print axioms Speedrun.Warps.Mouth.bounds
#print axioms Speedrun.Warps.Mouth.witness
