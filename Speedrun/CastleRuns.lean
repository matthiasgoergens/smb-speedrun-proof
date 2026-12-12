import Speedrun.DashWitness
import Speedrun.Offsets

namespace Speedrun.Warps.CastleRuns
open World11 Offsets

/-- Distance in subpixels measured from a fresh land start.
Translate the initial X to 40 for Dash. -/
def Run (k : Nat) (d : Int) :=
  32 ≤ k ∧ ∃ p : Nat → Dash.Sample, (p 0).x ≤ 10240 ∧ (p 0).v ≤ 0 ∧
    (∀ i < k, Dash.Step i (p i) (p (i+1))) ∧ d ≤ (p k).x - 10240

theorem run_bound (h : Run k d) : d ≤ 640*(k : Int) - 10704 := by
  obtain ⟨lo,p,x,v,steps,last⟩ := h
  have := (Dash.bound p k x v steps).1
  have eq := Dash.tail (k-32)
  rw [show 32+(k-32) = k by omega] at eq
  omega

theorem run_ok {k : Nat} (lo : 32 ≤ k) (hi : k < 360)
    (dmax : d ≤ 640*(k : Int) - 10736) : Run k d := by
  refine ⟨lo,Dash.witness,by decide,by decide,fun i h =>
    Dash.witness_steps i (by omega),?_⟩
  by_cases h : k = 32
  · subst k; simp [Dash.witness]; omega
  unfold Dash.witness
  split <;> dsimp <;> omega

/-- A stretch starting at an arbitrary state. f bounds movement
in sixteenths of a pixel per tick in the direction of travel. -/
def Stretch (k : Nat) (f : Nat → Int) (d : Int) :=
  ∃ x, Window x 0 k (fun i => 256*f i) ∧ d ≤ x k - x 0

def span (k : Nat) (f : Nat → Int) := 640*(k : Int) - deficit (fun i => 256*f i) k

theorem stretch_iff : Stretch k f d ↔ d ≤ span k f := by
  constructor
  · rintro ⟨x,w,h⟩
    have := charge w
    rw [Nat.zero_add] at this
    unfold lost at this
    unfold span
    omega
  · intro h
    refine ⟨fun i => span i f,?_,?_⟩
    · intro i hi
      simp only [Nat.zero_add,span,deficit]
      omega
    · simp [span,deficit] at h ⊢
      omega

/-- Either clear the first drop with walking speed through tick 30
or reach a landing below X = 61 at tick 26. Give away full doubled
running acceleration from that point. -/
def falling (i : Nat) : Int := min 24 ((304*((i : Int)+1))/256)
def release (i : Nat) : Int := (6399 + 456*((i : Int)+1))/256

def Loop (n : Nat) :=
  ∃ k x d, ((k = 30 ∧ Stretch 30 falling (x - 40*256)) ∨
    (k = 26 ∧ x < 61*256)) ∧ Stretch 9 release d ∧ k+9 ≤ n ∧
    1300*256 ≤ x + d + 640*((n : Int)-k-9)

theorem loop_lower (h : Loop n) : 524 ≤ n := by
  obtain ⟨k,x,d,branch,gain,time,pipe⟩ := h
  rw [stretch_iff,show span 9 release = 4800 by decide] at gain
  rcases branch with ⟨rfl,w⟩ | ⟨rfl,_⟩
  · rw [stretch_iff,show span 30 falling = 7680 by decide] at w
    omega
  · omega

theorem loop_ref : Loop 524 :=
  ⟨30,70*256,4800,.inl ⟨rfl,stretch_iff.mpr (by decide)⟩,
    stretch_iff.mpr (by decide),by decide,by decide⟩

/-- After a side hit, lose one more pixel and one stationary
update. Permit 456 then 416 acceleration up to walking speed. -/
def climb (i : Nat) : Int := min 24 ((255+456+416*(i : Int))/256)

def Clip (n : Nat) :=
  ∃ k x d, Run k (x - 1848*256) ∧ 2419*256 ≤ x ∧ x < 2419*256+192 ∧
    Stretch 18 climb d ∧ k+20 ≤ n ∧
    2436*256 ≤ x - 256 + d + 640*((n : Int)-k-20)

theorem clip_lower (h : Clip n) : 267 ≤ n := by
  obtain ⟨k,x,d,run,lo,hi,w,time,pipe⟩ := h
  have := run_bound run
  rw [stretch_iff,show span 18 climb = 4416 by decide] at w
  omega

theorem clip_ref : Clip 267 :=
  ⟨246,2419*256+48,4416,run_ok (by decide) (by decide) (by decide),
    by decide,by decide,stretch_iff.mpr (by decide),by decide,by decide⟩

def Axe (n : Nat) := Run n ((4804-4152)*256)

theorem axe_lower (h : Axe n) : 278 ≤ n := by
  have := run_bound h
  omega

theorem axe_ref : Axe 278 := run_ok (by decide) (by decide) (by decide)

end Speedrun.Warps.CastleRuns
#print axioms Speedrun.Warps.CastleRuns.loop_lower
#print axioms Speedrun.Warps.CastleRuns.clip_lower
#print axioms Speedrun.Warps.CastleRuns.axe_lower
