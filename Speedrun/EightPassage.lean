import Speedrun.EightContact

namespace Speedrun.Warps.Skid
open Selector

structure PassageCode (rom : ROM) : Prop where
  entry : FootRoute.EntryCode rom
  exit : ∀ y v z w, FootRoute.Passage rom y v z w →
    FootPass rom v ∧ OffsetPass rom y ∧ z = y ∧ w = v
  transit : ToFeet.Code rom

/-- Link the outputs at the wall return to the inputs of the next
airborne call, then follow the post-movement path to the next probe.
Only the first four calls need the saved rate from the launch. -/
def ProbeSeries (rom : ROM) (x : Nat → Int) (a i : Nat) :=
  ∃ (y v z w : Nat → Int) (g : Nat),
    ProbeLaunch rom x a i (v 0) g ∧
    (∀ k < 8, (0 < k → g = 144) →
      LinkedStep rom (x (i+k)) (x (i+k+1)) (y k) (v k) (z k) (w k)) ∧
    (g = 144 → ∀ k < 7, ∃ f, 96 ≤ f ∧ f ≤ 144 ∧ (k < 4 → f = g) ∧
      ToFeet.Step rom (z k) (w k) (y (k+1)) (v (k+1)) f)

def EightPassage (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∃ i, a+1 ≤ i ∧ i+8 ≤ b ∧ EightRegion x a b i ∧ ProbeSeries rom x a i

theorem EightPassage.project (code : WorldStore.ContactCode rom) (air : Air.Code rom)
    (strip : StripCode rom) (pass : PassageCode rom)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (motion : FreezeSearch.MotionPrefix x a b) (path : EightPassage rom x a b) :
    EightCheck rom x a b := by
  obtain ⟨i,lo,early,region,y,v,z,w,g,launch,probes,calls⟩ := path
  have rapid := region.rapid candidate opening motion
  have contact (k : Nat) (h : k < 8) (fast : 0 < k → g = 144) :
      RapidStep rom (x (i+k)) (x (i+k+1)) (y k) (v k) ∧ z k = y k ∧ w k = v k := by
    obtain ⟨gain,left,right⟩ := rapid k h
    have foot := RapidChoice.required code.pair.movement code.pair.wall code.loop
      code.column strip (probes k h fast) gain left right
    obtain ⟨sign,depth,pos,speed⟩ := pass.exit _ _ _ _ foot
    exact ⟨.inr (.inr ⟨foot.height pass.entry,sign,depth⟩),pos,speed⟩
  refine ⟨i,y,v,g,lo,early,region,launch,fun k h f ↦ (contact k h f).1,?_⟩
  intro fast k h down cap _
  obtain ⟨_,pos,speed⟩ := contact k (by omega) (fun _ ↦ fast)
  obtain ⟨f,low,high,rate,call⟩ := calls fast k h
  rw [pos,speed] at call
  have update := call.integrate pass.transit air code.pair.movement code.gravity down (by omega)
  exact ⟨fun first ↦ .inr (rate first ▸ update),fun _ ↦ ⟨f,low,high,update⟩⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.EightPassage.project
