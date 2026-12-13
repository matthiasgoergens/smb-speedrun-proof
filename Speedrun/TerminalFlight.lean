import Speedrun.TerminalFall
import Speedrun.JumpFlight

namespace Speedrun.Warps.Skid
open World11.Descent World11.Jump

private theorem medium (origin : Int) (hold n : Nat) :
    let s := flight .medium origin hold n
    ∃ holding, MediumFlight origin holding s.y s.v ∧
      (s.v < 0 → 0 < s.hold → holding = true) := by
  induction n with
  | zero =>
    simp only [flight,init,launch,Int.mul_comm origin]
    exact ⟨true,.launch,by simp⟩
  | succ n ih =>
    obtain ⟨holding,prev,active⟩ := ih
    rw [flight]
    let s := flight .medium origin hold n
    by_cases up : s.v < 0 ∧ 0 < s.hold
    · have := active up.1 up.2
      subst holding
      refine ⟨true,?_,by simp⟩
      change MediumFlight origin true (step .medium s).y (step .medium s).v
      simp [step,up,gravity,show ¬ 1024 ≤ s.v+30 by omega]
      exact .held prev
    · refine ⟨false,?_,?_⟩
      · apply MediumFlight.fall prev
        change (step .medium s).v = s.v+96 ∨ 1024 ≤ (step .medium s).v
        simp only [step,up,↓reduceIte,gravity]
        split <;> omega
      · change (step .medium s).v < 0 → 0 < (step .medium s).hold → false = true
        simp only [step,up,↓reduceIte,gravity]
        split <;> omega

private theorem fast (origin : Int) (hold n : Nat) (hi : hold ≤ 32) :
    let s := (World11.Bonus.launch hold).after n
    flight .fast origin hold n = ⟨origin*256+s.y,s.v,s.hold⟩ := by
  induction n with
  | zero => simp [flight,init,launch,World11.Bonus.Flight.after,World11.Bonus.launch]
  | succ n ih =>
    have exp := fastExpired hi n
    dsimp only at ih exp ⊢
    rw [flight,ih,World11.Bonus.Flight.after_add]
    simp only [World11.Bonus.Flight.after,World11.Bonus.Flight.step,step,gravity,Int.add_assoc]
    split <;> split <;> simp_all <;> omega

/-- Even the fast jump's overshoot cannot skip all five landing
pixels. For slower classes the clamp catches the speed below 1152. -/
theorem flightPixel (c : Class) (origin : Int) (hold n : Nat)
    (lo : 1 ≤ hold) (hi : hold ≤ 32) :
    let s := flight c origin hold n
    (s.y+s.v)/256 ≤ s.y/256+5 := by
  by_cases quick : c = .fast
  · subst c
    rw [fast origin hold n hi]
    have := fastFlightCap lo hi n
    dsimp only [HeightSpeed] at this ⊢
    omega
  have cap : (flight c origin hold n).v < 1152 := by
    induction n with
    | zero => cases c <;> simp [flight,init,launch]
    | succ n ih =>
      rw [flight]
      cases c <;> try contradiction
      all_goals simp only [step,gravity] <;> repeat' split <;> omega
  dsimp only
  omega

/-- Instantiate the last descent from any jump class and any
elapsed time since launch. The horizontal calls and the observed
collision paths are still separate evidence. -/
theorem TerminalFall.ofJump (c : Class) (origin : Int) (hold delay : Nat)
    (height : origin ≤ 185) (lo : 1 ≤ hold) (hi : hold ≤ 32)
    (cap : ∀ t, i ≤ t → t < b → x (t+1) - x t ≤ (256 : Int)) :
    let q := fun t ↦ flight c origin hold (delay + (t-i))
    (∀ t, i ≤ t → t < b → x t < x (t+1) →
      117*256 ≤ (q t).y ∧ (q t).y < 176*256 ∧ 1280 ≤ (q t).y%4096 ∧ 0 ≤ (q t).v) →
    (∀ j, i+8 ≤ j → j < b → x j < x (j+1) → ∀ t, i < t → t < j →
      x (t+1) ≤ x t → (q t).y%4096 < 1280 →
      LandingTrace rom (x (t+1)) (q t).y (q t).v) →
    i < b → x i < x (i+1) →
    TerminalFall rom x (fun t ↦ (q t).y) (fun t ↦ (q t).v) i b (minimum c) := by
  intro q advance land time first
  refine ⟨by cases c <;> decide,cap,advance,?_,land,?_⟩
  · intro j gap finish gain t start before
    have next (u : Nat) (l : i ≤ u) : q (u+1) = World11.Descent.step c (q u) := by
      unfold q
      rw [show delay+(u+1-i) = delay+(u-i)+1 by omega,flight]
    rw [next t start]
    have fall : 0 ≤ (q t).v := by
      clear before
      induction start with
      | refl => exact (advance i (by omega) time first).2.2.2
      | @step u l ih =>
        have lower := (update c (q u) 1 (by omega)).2.2 ih
        have rate : 96 ≤ minimum c := by cases c <;> decide
        rw [Nat.succ_eq_add_one,next u l]
        omega
    exact ⟨Int.le_refl _,(update c (q t) 1 (by omega)).2.2 fall,
      flightPixel c origin hold _ lo hi⟩
  intro rate down slow
  have cls : c = .medium := by cases c <;> simp [minimum] at *
  subst c
  have firstY := (advance i (by omega) time first).1
  obtain ⟨holding,proof,_⟩ := medium origin hold (delay+(i-i))
  exact ⟨origin,holding,safeOrigin (.inl ⟨height,by omega⟩),proof⟩

/-- Nine consecutive descending probes in the advancing offsets
cannot occur above the normal floor. The integer step bound rules
out jumping over all five landing offsets between probes. -/
theorem noNineProbes (c : Class) (origin : Int) (hold delay : Nat)
    (height : origin ≤ 185) (lo : 1 ≤ hold) (hi : hold ≤ 32)
    (probes : ∀ k ≤ 8, let f := flight c origin hold (delay+k)
      117*256 ≤ f.y ∧ 1280 ≤ f.y%4096 ∧ 0 ≤ f.v) : False := by
  let q := fun k ↦ flight c origin hold (delay+k)
  let row := (q 0).y/4096
  have start : 117*256 ≤ (q 0).y ∧ 1280 ≤ (q 0).y%4096 ∧ 0 ≤ (q 0).v := probes 0 (by decide)
  have next (k : Nat) : q (k+1) = step c (q k) := by
    unfold q
    rw [← Nat.add_assoc,flight]
  have below (k : Nat) (time : k ≤ 8) : (q k).y < 4096*row + 4096 := by
    induction k with
    | zero => unfold row; omega
    | succ k ih =>
      have bound : ((q k).y+(q k).v)/256 ≤ (q k).y/256+5 :=
        flightPixel c origin hold (delay+k) lo hi
      have pos : (q (k+1)).y = (q k).y+(q k).v := by rw [next]; rfl
      have band : 1280 ≤ (q (k+1)).y%4096 := (probes (k+1) time).2.1
      have := ih (by omega)
      omega
  have limit := below 8 (by decide)
  have bottom : 4096*row + 1280 ≤ (q 0).y := by unfold row; omega
  have rate : 96 ≤ minimum c := by cases c <;> decide
  obtain ⟨gravity,slow,distance⟩ := (bandSpan (y := fun i ↦ (q i).y)
    (v := fun i ↦ (q i).v) 0 8 (by decide) rate start.2.2 (by omega)
    (fun t _ h ↦ by
      rw [next]
      exact ⟨Int.le_refl _,(update c (q t) 1 (by omega)).2.2 (probes t (by omega)).2.2⟩)
    ).2.2.2 (by decide)
  have cls : c = .medium := by cases c <;> simp [minimum] at *
  subst c
  obtain ⟨_,proof,_⟩ := medium origin hold (delay+0)
  have safe : SafeOrigin row origin := safeOrigin (.inl ⟨height,by unfold row; omega⟩)
  have miss : (q 0).y < 4096*row + 1280 ∨ 4096*row + 1408 ≤ (q 0).y + 8*(q 0).v :=
    proof.miss safe start.2.2 slow
  omega

#print axioms noNineProbes

/-- The origin restriction matters in the vertical model alone.
These nine phases all lie in the first advancing band. -/
theorem ninthExamples :
    (List.range 9).all (fun k ↦
      let a := flight .medium 186 28 (30+k)
      let b := flight .medium 187 31 (32+k)
      decide (117*256 ≤ a.y ∧ a.y < 128*256 ∧ 0 ≤ a.v ∧
              117*256 ≤ b.y ∧ b.y < 128*256 ∧ 0 ≤ b.v)) = true := by
  decide +kernel

/-- The speed and hold evolution of a medium jump are independent
of the launch fraction. Add that fraction to each height. -/
def EightProbes (levels v frac : Int) (hold first : Nat) :=
  (flight .medium (112+16*levels) hold first).v = v ∧
  ∀ j : Fin 8, let s := flight .medium (112+16*levels) hold (first+j.val)
              117*256 ≤ s.y+frac ∧ s.y+frac < 128*256 ∧ 0 ≤ s.v

private theorem betweenProbes (left : EightProbes levels v l hold first)
    (right : EightProbes levels v r hold first) (lo : l ≤ frac) (hi : frac ≤ r) :
    EightProbes levels v frac hold first := by
  refine ⟨left.1,fun j ↦ ?_⟩
  have a := left.2 j
  have b := right.2 j
  dsimp only at a b ⊢
  omega

/-- Every remaining phase really permits eight probes in the first
wall band in the vertical model, for every stated launch fraction. -/
theorem EightPhase.realised (hit : EightPhase levels v frac) (lo : 0 ≤ frac) (hi : frac < 256) :
    ∃ hold first, 1 ≤ hold ∧ hold ≤ 32 ∧ EightProbes levels v frac hold first := by
  rcases hit with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩
  · refine ⟨1,12,by decide,by decide,betweenProbes ?_ ?_ lo h⟩
    all_goals unfold EightProbes; decide +kernel
  · refine ⟨8,17,by decide,by decide,betweenProbes ?_ ?_ lo h⟩
    all_goals unfold EightProbes; decide +kernel
  · refine ⟨16,22,by decide,by decide,betweenProbes ?_ ?_ lo h⟩
    all_goals unfold EightProbes; decide +kernel
  · refine ⟨17,23,by decide,by decide,betweenProbes ?_ ?_ lo h⟩
    all_goals unfold EightProbes; decide +kernel
  · refine ⟨18,24,by decide,by decide,betweenProbes ?_ ?_ h (by omega : frac ≤ 255)⟩
    all_goals unfold EightProbes; decide +kernel

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.EightPhase.realised
#print axioms Speedrun.Warps.Skid.flightPixel
#print axioms Speedrun.Warps.Skid.TerminalFall.ofJump
#print axioms Speedrun.Warps.Skid.ninthExamples
