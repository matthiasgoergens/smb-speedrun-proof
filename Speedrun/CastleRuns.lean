import Speedrun.Raised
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

/-- Five ticks after wall contact begin the climb. On the last
tick use the Down-input bound if the entry would be on tick 20.
Earlier transitions may use running speed, including on the pipe. -/
def Clip (n : Nat) :=
  ∃ k x j, ∃ (p : Nat → World11.Accel.State), Run k (x - 1848*256) ∧ 2419*256 ≤ x ∧
    k+5+j = n ∧ Raised.Start (p 0) ∧
    (∀ i < j, Raised.Step (if i+1 = j then i else 0) (p i) (p (i+1))) ∧
    2436*256 ≤ (p j).x

theorem clip_lower (h : Clip n) : 267 ≤ n := by
  obtain ⟨k,x,j,p,run,lo,time,start,steps,goal⟩ := h
  have := run_bound run
  by_cases short : j ≤ 15
  · have path : ∀ i < j, Raised.Step i (p i) (p (i+1)) := by
      intro i hi
      specialize steps i hi
      by_cases endStep : i+1 = j
      · simpa [endStep] using steps
      have early : i ≠ 14 := by omega
      simpa [Raised.Step,Raised.last,endStep,early] using steps
    have := Raised.bound p start path short
    omega
  omega

/-- The replay with B and Right from tick 17. Displacements in
sixteenths from X = 2419, packed speeds and facing bytes. -/
private def climbSample (i : Nat) : World11.Accel.State :=
  let (d,v,f) := ([
    (-1,1536,2),(6,1952,2),(15,2368,2),(25,2784,2),(37,3200,2),
    (51,3616,2),(66,4032,2),(83,4448,3),(102,4864,3),(122,5280,3),
    (144,5696,3),(167,6112,3),(192,6568,1),(218,6796,1),(245,7024,1),
    (271,6872,1),(297,6720,1)] : List (Int × Int × Nat))[i]?.getD (0,0,0)
  ⟨2419*256 + 16*d,v,f,1,true,decide (i < 7)⟩

/-- The 19th move gains 27 sixteenths, violating the old walking
cap of 24. After the Down input the right foot is still short. -/
theorem running_control :
    (climbSample 14).x - (climbSample 13).x = 27*16 ∧
    (climbSample 15).x = 2436*256-16 := by decide

theorem clip_ref : Clip 267 := by
  refine ⟨246,2419*256+48,16,climbSample,run_ok (by decide) (by decide) (by decide),
    by decide,by decide,Or.inl ⟨by decide,by decide⟩,?_,by decide⟩
  have table : ∀ i : Fin 16, Raised.Step (if i.val+1 = 16 then i.val else 0)
      (climbSample i.val) (climbSample (i.val+1)) := by
    unfold Raised.Step
    decide +kernel
  exact fun i hi => table ⟨i,hi⟩

def Axe (n : Nat) := Run n ((4804-4152)*256)

theorem axe_lower (h : Axe n) : 278 ≤ n := by
  have := run_bound h
  omega

theorem axe_ref : Axe 278 := run_ok (by decide) (by decide) (by decide)

end Speedrun.Warps.CastleRuns
#print axioms Speedrun.Warps.CastleRuns.loop_lower
#print axioms Speedrun.Warps.CastleRuns.clip_lower
#print axioms Speedrun.Warps.CastleRuns.axe_lower
