import Speedrun.Freeze

namespace Speedrun.Warps.Scroll

/-- Free movement after recovery. The camera may advance by up to
the positive whole-pixel displacement. Reversing from rest or rightward
motion can initially move left by up to half a pixel. -/
inductive Travel : Nat → Int → Int → Int → Int → Bool → Prop where
  | start : Travel 0 x l x l false
  | move (prev : Travel n x l y m backwards)
      (speed : -640 ≤ z-y ∧ z-y ≤ 640)
      (reverse : backwards = false → -128 ≤ z-y)
      (camera : z/256 - k - (y/256 - m) ≤ max 0 (z/256 - y/256)) :
      Travel (n+1) x l z k (decide (z < y))

/-- In a leftward stretch the fractional part can turn a short
step into a full pixel of lost lead. Save the unused rounding
allowance for the next move in the same stretch. -/
def reserve (x : Int) (left : Bool) : Int :=
  if left then 2*(255 - x%256) else 0

theorem loss (h : Travel n x l y m b) :
    512*(l-m) + reserve y b ≤ 640*(n : Int) - (y-x) := by
  induction h with
  | start => simp [reserve]
  | @move n x l y m b z k prev speed reverse camera ih =>
    rw [Int.natCast_add,Int.natCast_one,Int.mul_add]
    cases b <;> by_cases step : z < y <;>
      simp [reserve,step] at ih reverse ⊢ <;> omega

/-- A prefix may finish at any point before braking. Even if
the free section reduces the lead, the score cannot improve. -/
def Approach (t : Nat) (pos lead : Int) :=
  ∃ a x l n b, Freeze.Prefix a x l ∧ Travel n x l pos lead b ∧ a+n = t

theorem direct (p : Freeze.Prefix t pos lead) : Approach t pos lead :=
  ⟨t,pos,lead,0,false,p,.start,rfl⟩

theorem cost (p : Approach t pos lead) :
    90512 ≤ 640*(t : Int) + 512*lead - pos := by
  obtain ⟨a,x,l,n,b,p,h,rfl⟩ := p
  have := Freeze.cost p
  have := loss h
  have : 0 ≤ reserve pos b := by unfold reserve; split <;> omega
  omega

end Speedrun.Warps.Scroll
#print axioms Speedrun.Warps.Scroll.loss
#print axioms Speedrun.Warps.Scroll.cost
