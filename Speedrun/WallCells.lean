import Speedrun.WallCoin
import Speedrun.RunPost

namespace Speedrun.Warps.Skid.PadMotion.Sites
open Selector Draw

/-- An initially cleared buffer needs no lower bound on parser
progress. With unknown initial RAM, require enough paid scroll to
have drawn column 29. Neither case requires any particular tile
to survive collection or another clear. -/
def Buffer (rom : ROM) (t : RAM) :=
  ∃ edge r loss c task, edge ≤ (coord t / 256).toNat ∧
    (FieldTo rom 11 (Fresh rom) edge r loss c task t ∨
      (FieldTo rom 11 (fun _ ↦ True) edge r loss c task t ∧ 96 + r + loss < edge))

theorem Buffer.history (buf : Buffer rom t) (hi : coord t < 468*256) : HistoryTo rom 11 t := by
  obtain ⟨edge,r,loss,c,task,bound,fresh|⟨path,paid⟩⟩ := buf
  · exact fresh.fresh (by omega)
  exact path.ready (by omega) paid

private theorem rows (tiles : Tiles rom) (hist : HistoryTo rom 11 t) :
    t 0x61d = 0 ∧ t 0x62d = 0 ∧ t 0x63d = 0 ∧
    t 0x64d = 0 ∧ t 0x65d = 0 ∧ t 0x66d = 0 ∧ (t 0x67d = 0 ∨ t 0x67d = 0xc2) := by
  have clear (i : Nat) (lo : 4 ≤ i) (hi : i ≤ 9) : t (address 29 i) = 0 := by
    have idx : [82,82,82,82,0,0,0,0,0,0,194,84,84][i]? = some 0 := by
      have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    exact (hist.cell tiles.layout lo (by omega) idx).elim id id
  exact ⟨clear 4 (by decide) (by decide),clear 5 (by decide) (by decide),
    clear 6 (by decide) (by decide),clear 7 (by decide) (by decide),
    clear 8 (by decide) (by decide),clear 9 (by decide) (by decide),
    hist.cell tiles.layout (i := 10) (v := 194) (by decide) (by decide) rfl⟩

private theorem setup (s : CPU) (page : s.ram 0x6d = 1)
    (pixel : s.ram 0x86 = BitVec.ofNat 8 (p-256))
    (size : s.ram 0xeb = 14) (coin : s.ram 0x67d = 0xc2) :
    withCoin s p (s.ram 0xce).toNat = s := by
  have height : s.ram 0xce = BitVec.ofNat 8 (s.ram 0xce).toNat := by simp
  unfold withCoin
  simp only [sameStore _ _ _ page,sameStore _ _ _ pixel,sameStore _ _ _ size,
    sameStore _ _ _ height,sameStore _ _ _ coin]

theorem Tiles.underfoot (tiles : Tiles rom) (hist : HistoryTo rom 11 s.ram)
    (page : s.ram 0x6d = 1) (pixel : s.ram 0x86 = BitVec.ofNat 8 (p-256))
    (lo : 462 ≤ p) (hi : p < 468) (size : s.ram 0xeb = 14)
    (band : FootBand (s.ram 0xce).toNat)
    (first : ∀ test, leftFoot rom s test = test l)
    (second : ∀ test, rightFoot rom l test = test r) :
    s.ram (leftCell (s.ram 0xce).toNat) = 0 := by
  obtain ⟨_,_,_,a,b,c,d⟩ := rows tiles hist
  unfold FootBand at band
  unfold leftCell
  let i := ((s.ram 0xce).toNat - 112)/16
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  change s.ram (0x64d + 16*i) = 0
  rcases index with h|h|h|h <;> rw [h]
  · exact a
  · exact b
  · exact c
  rcases d with clear|coin
  · exact clear
  have closed := tiles.foot s p (s.ram 0xce).toNat lo hi (by omega) band.2.1
  rw [setup s page pixel size coin,secondFoot,first] at closed
  have reach := second (fun _ ↦ true)
  unfold rightFoot at reach
  have ok := execute_mono _ _ _ (fun _ ↦ true) (fun _ _ ↦ rfl) _ _ _ _ _ reach
  rw [closed] at ok
  contradiction

theorem Tiles.left (tiles : Tiles rom) (hist : HistoryTo rom 11 s.ram)
    (page : s.ram 0x6d = 1) (pixel : s.ram 0x86 = BitVec.ofNat 8 (p-256))
    (lo : 462 ≤ p) (hi : p < 468) (size : s.ram 0xeb = 14)
    (high : (s.ram 0xce).toNat < 184) (continues : sidePickup rom s = false) :
    sideColumn s p (s.ram 0xce).toNat = s := by
  obtain ⟨a,b,c,d,e,f,g⟩ := rows tiles hist
  have height : s.ram 0xce = BitVec.ofNat 8 (s.ram 0xce).toNat := by simp
  unfold sideColumn sideAt
  simp only [sameStore _ _ _ page,sameStore _ _ _ pixel,sameStore _ _ _ height,
    sameStore _ _ _ size,sameStore _ _ _ a,sameStore _ _ _ b,sameStore _ _ _ c,
    sameStore _ _ _ d,sameStore _ _ _ e,sameStore _ _ _ f]
  split
  · rfl
  rcases g with clear|coin
  · exact sameStore _ _ _ clear
  have exit := tiles.side s p (s.ram 0xce).toNat lo hi (by omega) high
  rw [setup s page pixel size coin,continues] at exit
  contradiction

#print axioms Tiles.underfoot
#print axioms Tiles.left
end Speedrun.Warps.Skid.PadMotion.Sites
