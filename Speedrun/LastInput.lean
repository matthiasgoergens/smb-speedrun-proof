import Speedrun.AnyPercent
import Speedrun.Coast

namespace Speedrun.Warps.LastInput
open Coast

/-- The small player's body is X+3..13 and Y+20..32.
Assume the front enemy box is active on this collision check. -/
def Clear (x y bx byPos : Int) :=
  x+13 < bx ∨ bx+16 < x+3 ∨ y+32 < byPos+2 ∨ byPos+21 < y+20

/-- On an earliest axe schedule only, require an active enemy in
a broad rectangle 34 ticks before contact. A surviving jump already
in progress must avoid the enemy. -/
def Guard (axe : Nat) (a : Arc) (h n : Nat) :=
  axe = 17865 → 34 ≤ n →
    ∃ d bx byPos : Int, CastleRuns.Run 244 d ∧
      4804*256 ≤ 4152*256+d+34*640 ∧
      4707 ≤ bx ∧ bx ≤ 4732 ∧ 84 ≤ byPos ∧ byPos ≤ 115 ∧
      Clear (4152+d/256) ((atTick a h (n-34)).y/256) bx byPos

theorem blocked : ¬ Guard 17865 .run 22 44 := by
  intro guard
  obtain ⟨d,bx,y,run,pace,lo,hi,top,bottom,clear⟩ := guard rfl (by decide)
  have := CastleRuns.run_bound run
  rw [show (atTick .run 22 (44-34)).y/256 = 85 by decide] at clear
  unfold Clear at clear
  omega

/-- Both times are one-based QuickNES frames after dropping the
first two neutral FM2 rows. -/
def Model (ws : List Nat) (last axe : Nat) :=
  AnyPercent.Model ws axe ∧ last ≤ axe ∧
  ∃ a h n, Jump last axe a h n ∧ Guard axe a h n

theorem minimum (model : Model ws last axe) : 17844 ≤ last := by
  obtain ⟨path,_,a,h,n,jump,guard⟩ := model
  have := (AnyPercent.minimum path).1
  obtain ⟨limit,eq⟩ := cutoff jump
  by_cases early : last < 17844
  · obtain ⟨rfl,rfl,rfl⟩ := eq (by omega)
    have : axe = 17865 := by omega
    subst axe
    exact False.elim (blocked guard)
  omega

/-- Allow the swim-to-castle transfer one extra elapsed frame. -/
private def delayed : Direct 17866 :=
  { referenceSplits with last := 2645, elapsed := by decide }

theorem delayed_axe : AnyPercent.Model target 17866 := by
  refine ⟨.inl (.via (a := 3812) (b := 14054) (.one (by decide))
    (.inl (paid_iff.mpr (by decide)))
    (.via (a := 3957) (b := 10097) (.four (by decide))
      (.inl (paid_iff.mpr (by decide))) (.axe (.inl (paid_iff.mpr (by decide)))))),
    fun _ => .inl ⟨delayed,covered_reference,.inl Wall.reference,
      FourTwo.attainable (by decide),?_⟩⟩
  apply AnyPercent.Castle.route
  obtain ⟨a,b,c,d,e,l,p,t,s,f,time⟩ := AnyPercent.castle_ref
  exact ⟨a,b,c,d,e,l,p,t,s,f,Nat.le_trans time (by decide)⟩

theorem n1 : Model target 17844 17866 :=
  ⟨delayed_axe,by decide,.run,22,44,
    ⟨by decide,by decide,by decide,by decide⟩,
    fun h => False.elim ((by decide : 17866 ≠ 17865) h)⟩

theorem happy : Model target 17847 17865 :=
  ⟨AnyPercent.accepts,by decide,.run,6,24,
    ⟨by decide,by decide,by decide,by decide⟩,
    fun _ h => False.elim ((by decide : ¬ 34 ≤ 24) h)⟩

theorem optimal : Model target 17844 17866 ∧
    ∀ ws last axe, Model ws last axe → 17844 ≤ last :=
  ⟨n1,fun _ _ _ => minimum⟩

/-- Dropping the enemy condition admits an earlier release. -/
theorem without_guard : AnyPercent.Model target 17865 ∧ Jump 17843 17865 .run 22 44 :=
  ⟨AnyPercent.accepts,by constructor <;> decide⟩

end Speedrun.Warps.LastInput
#print axioms Speedrun.Warps.LastInput.optimal
#print axioms Speedrun.Warps.LastInput.happy
#print axioms Speedrun.Warps.LastInput.without_guard
