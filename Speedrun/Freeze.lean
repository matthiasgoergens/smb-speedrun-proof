import Speedrun.CastleRuns

namespace Speedrun.Warps.Freeze
open CastleRuns

/-- x 0 is the last collision push. Index v i gives the speed
for the move from x i to x (i+1). A change of facing can borrow
credit for a single larger acceleration. -/
structure Recovery (x v credit : Nat → Int) (gain reserve : Int) : Prop where
  position : ∀ i < 30, x (i+1) = x i + 16*(v i / 256)
  bank : ∀ i < 30, 0 ≤ credit i ∧ credit i ≤ reserve
  accel : ∀ i < 29, v (i+1) + credit (i+1) ≤ v i + credit i + gain

theorem growth (r : Recovery x v c g b) (i k : Nat) (h : i+k < 30) :
    v (i+k) + c (i+k) ≤ v i + c i + (k : Int)*g := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih (by omega)
    have := r.accel (i+k) (by omega)
    rw [← Nat.add_assoc, Int.natCast_add,Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

/-- During the freeze a pixel of progress also adds a pixel to
the eventual return trip. Pair each update with its counterpart
after scrolling resumes, cancelling the unknown thaw position. -/
theorem pair (r : Recovery x v c g b) (bound : 15*g+b ≤ 256*m) :
    x 30 - x 15 ≤ x 15 - x 0 + 240*m := by
  have loop (i : Nat) (hi : i ≤ 15) :
      x (i+15) - x 15 ≤ x i - x 0 + (i : Int)*(16*m) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have a := growth r i 15 (by omega)
      rw [show (↑(15 : Nat) : Int) = 15 by decide] at a
      have := r.bank i (by omega)
      have := r.bank (i+15) (by omega)
      have := r.position i (by omega)
      have := r.position (i+15) (by omega)
      rw [show i.succ+15 = i+15+1 by omega,
        Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega
  have last := loop 15 (by decide)
  rw [show 15+15 = 30 by decide,show (↑(15 : Nat) : Int) = 15 by decide] at last
  omega

/-- A standing recovery with the normal friction of 228. -/
def follow (i : Nat) : Int := (711 + 228*(30+(i : Int)))/256

/-- The entrance fall and free running until the first wall hit.
At impact allow at most 1.5 pixels of progress. -/
def Entry (t walk : Nat) (hit : Int) :=
  ∃ d, Stretch 50 (fun i => Offsets.drop i / 256) d ∧ 51+walk ≤ t ∧
    hit ≤ 40*256 + d + 640*((t : Int)-51-walk) + 384*(walk+1 : Int)

/-- The two approaches differ in the walk before impact, the
time spent pushing into the wall and the acceleration after it.
The shorter drift pays twelve walking moves and an impact. -/
inductive Clip (k : Nat) (hit : Int) (x : Nat → Int) (d : Int) (t : Nat) : Prop where
  | high (entry : Entry k 0 hit) (duration : k+14+30 ≤ t)
      (drift : hit+2432 ≤ x 0)
      (motion : ∃ v c, Recovery x v c 304 152)
      (free : d ≤ 640*((t : Int)-k-44))
  | low (entry : Entry k 12 hit) (duration : k+7+30+14 ≤ t)
      (drift : hit+1664 ≤ x 0)
      (motion : ∃ v c, Recovery x v c 228 0)
      (tail : Stretch 14 follow (d-640*((t : Int)-k-51)))

/-- left is the screen origin during the freeze. No minimum
post-wall lead or checkpoint loss is specified. -/
structure Prefix (t : Nat) (pos lead : Int) : Prop where
  path : ∃ k hit left x d,
    112 ≤ hit/256 - left ∧ x 15 / 256 - left ≤ lead ∧
    pos ≤ x 30 + d ∧
    Clip k hit x d t

theorem entry_cost (e : Entry t walk hit) : 7648 + 256*(walk : Int) ≤ 640*(t : Int)-hit := by
  obtain ⟨d,w,_,_⟩ := e
  rw [stretch_iff,show span 50 (fun i => Offsets.drop i / 256) = 14368 by decide] at w
  omega

theorem cost (p : Prefix t pos lead) :
    90512 ≤ 640*(t : Int) + 512*lead - pos := by
  obtain ⟨⟨k,hit,left,x,d,initial,freeze,endpt,branch⟩⟩ := p
  cases branch with
  | high e time drift motion free =>
    obtain ⟨v,c,r⟩ := motion
    have := entry_cost e
    have := pair r (m := 19) (by decide)
    omega
  | low e time drift motion tail =>
    obtain ⟨v,c,r⟩ := motion
    have := entry_cost e
    have := pair r (m := 14) (by decide)
    rw [stretch_iff,show span 14 follow = 7792 by decide] at tail
    omega

end Speedrun.Warps.Freeze
#print axioms Speedrun.Warps.Freeze.cost
