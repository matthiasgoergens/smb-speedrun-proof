import Speedrun.AnyPercent
import Speedrun.WarpCursor

namespace Speedrun.Warps.WorldStore
open Speedrun.Selector WarpGate WarpRooms

/-- A store has a definite output byte. A failed interpreter run
cannot witness a store, even with the constant true observation. -/
def Result (rom : ROM) (exit : Exit) (fuel pc : Nat) (s : CPU) (b : Byte) :=
  ∀ test : Byte → Bool, run rom exit (fun m => test (m 0x75f)) fuel pc s = test b

/-- Displayed worlds are one-based. The last index records a bound on
the camera origin in the warp room. Ordinary advances need no scroll. -/
inductive Change (rom : ROM) (source : Nat → Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | castle (s : CPU) (b : Byte) (stored : Result rom (.call 0x847b 0x9c03) 11 0x8461 s b) :
      Change rom source ((s.ram 0x75f).toNat+1) (b.toNat+1) 0
  | pipe (s : CPU) (b : Byte) (control : source w edge v)
      (stored : Result rom (.before 0xdf29) 18 0xdf0c (s.store 0x6d6 (BitVec.ofNat 8 v)) b) :
      Change rom source w (b.toNat+1) edge

def Legal (w v edge : Nat) :=
  Hop w v ∧ (w = 1 → v = 4 → 2816 ≤ edge) ∧ (w = 4 → v = 8 → 768 ≤ edge)

theorem ordinary (w : Nat) (lo : 1 ≤ w) (hi : w ≤ 7) : Legal w (w+1) 0 := by
  have next : Hop w (w+1) := by
    have : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .one (by decide)
    · exact .two
    · exact .three
    · exact .four (by decide)
    · exact .five
    · exact .six
    · exact .seven
  exact ⟨next,by omega,by omega⟩

/-- Any warp to World 4 or 8 requires a text write in the room.
Even the shorter World 4 ground room needs column 70. -/
theorem scroll {r : Room} (ok : valid r = true)
    (allowed : permitted (w,r.area) = true) (active : Active r w edge v)
    (far : destination v pixel = 4 ∨ destination v pixel = 8) :
    (w = 1 → 2816 ≤ edge) ∧ 768 ≤ edge := by
  obtain ⟨on,n,few,col,h,src⟩ := active
  have large : 1 < v := by
    apply Classical.byContradiction
    intro low
    have : v = 1 := by omega
    rw [this,(pipeRows pixel).2.1] at far
    split at far <;> try split at far
    all_goals omega
  unfold valid at ok
  have kind := (Bool.and_eq_true_iff.mp ok).2
  have small : n ≤ 1 := by split at kind <;> simp at kind <;> omega
  have mem := src.resolve_left (by omega)
  have range := WarpEdges.values h small (by
    unfold text
    split <;> (first | decide | split <;> decide))
  obtain ⟨_,_,paid⟩ := range.resolve_left (by omega)
  split at kind
  · simp at kind
    simp [kind.1,layout] at mem
    omega
  · simp at kind
    simp [kind.1] at mem
    omega
  · rename_i area
    simp [permitted,area] at allowed
    simp at kind
    simp [kind.1] at mem
    omega
  · simp at kind
    have := kind.1 _ mem
    contradiction

theorem pipe {r : Room} {rooms : List Room} {starts : List (Nat × Nat)}
    (a : starts.all permitted = true) (b : rooms.all valid = true)
    (load : Load starts rooms w r.area) (mem : r ∈ rooms) (active : Active r w edge v)
    (pixel : Nat) : Legal w (destination v pixel) edge := by
  have allowed : permitted (w,r.area) = true := by
    rcases load with root | ⟨s,hs,h⟩
    · exact List.all_eq_true.mp a _ root
    have ok := List.all_eq_true.mp b _ hs
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ h
  have bound := scroll (pixel := pixel) (List.all_eq_true.mp b _ mem) allowed active
  exact ⟨hop a b load mem active, fun one four => (bound (.inl four)).1 one,
    fun _ eight => (bound (.inr eight)).2⟩

inductive Log (step : Nat → Nat → Nat → Prop) : Nat → List Nat → List Nat → Prop where
  | axe : Log step 8 [8] []
  | via (event : step w v edge) (rest : Log step v ws es) : Log step w (w::ws) (edge::es)

variable {step : Nat → Nat → Nat → Prop}

def Sound (step : Nat → Nat → Nat → Prop) :=
  ∀ ⦃w v e⦄, step w v e → Legal w v e

theorem reprice (ok : Sound step) (p : Log step w ws es) :
    Path (fun i k => Aggregate.weight i = k) w ws (ws.map Aggregate.weight).sum := by
  induction p with
  | axe => exact .axe rfl
  | via event _ ih => exact .via (ok event).1 rfl ih

/-- Aggregate displacement and overhead, with no graph premise. -/
def Charge (ws : List Nat) (frames : Nat) :=
  ∃ pixels ticks fixed, Travel 640 pixels ticks ∧ ticks + fixed ≤ frames ∧
    (ws.map Aggregate.weight).sum ≤ 2*pixels + 5*fixed + Aggregate.allowance ws

def Model (step : Nat → Nat → Nat → Prop) (ws es : List Nat) (frames : Nat) :=
  Log step 1 ws es ∧
  (ws ≠ target → Charge ws frames ∨ Aggregate.Walk ws frames 4587) ∧
  (ws = target → AnyPercent.Intervals AnyPercent.CastleRoute frames)

theorem Log.targetEdges (ok : Sound step) (log : Log step 1 target es) :
    ∃ a b, es = [a,b] ∧ 2816 ≤ a ∧ 768 ≤ b := by
  unfold target at log
  cases log with
  | via one rest =>
    cases rest with
    | via four last =>
      cases last with
      | axe => exact ⟨_,_,rfl,(ok one).2.1 rfl rfl,(ok four).2.2 rfl rfl⟩
      | via _ impossible => cases impossible

theorem minimum (ok : Sound step) (model : Model step ws es frames) :
    17865 ≤ frames ∧ (frames = 17865 → ws = target ∧
      ∃ a b, es = [a,b] ∧ 2816 ≤ a ∧ 768 ≤ b) := by
  obtain ⟨log,detour,direct⟩ := model
  by_cases order : ws = target
  · refine ⟨AnyPercent.intervals_optimal.2 _ (direct order),fun _ => ⟨order,?_⟩⟩
    subst ws
    exact log.targetEdges ok
  · rcases detour order with ⟨pixels,ticks,fixed,travel,time,bound⟩ | walk
    · have := Aggregate.adaptive (frames := frames)
        ⟨_,pixels,ticks,fixed,reprice ok log,travel,time,bound⟩ order
      omega
    · have := Aggregate.walk_lower walk
      omega

theorem accepts (one : step 1 4 2816) (four : step 4 8 768) :
    Model step target [2816,768] 17865 :=
  ⟨.via one (.via four .axe),fun other => False.elim (other rfl),
    fun _ => AnyPercent.intervals_optimal.1⟩

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.minimum
