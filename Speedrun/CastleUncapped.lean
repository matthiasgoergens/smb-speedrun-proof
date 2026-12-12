import Speedrun.CastlePath

namespace Speedrun.Warps.CastlePath
open Room CastleRuns

/-- Which transfers pass at least one of the first two loops on foot? -/
def shortcutPair (r s : Room) : Bool :=
  match r, s with
  | start, turn | retry, turn | start, pool | retry, pool | raised, pool => true
  | _, _ => false

/-- Keep the actual camera value when testing a record. Require no
camera ceiling, even when the parser has stopped completely. -/
inductive Uncapped (finish : Room → Prop) (pick : Room → Room → Nat → Prop) :
    Room → Nat → List Room → Prop where
  | axe (tile : finish r) (run : r = final → Axe n) : Uncapped finish pick r n [r]
  | pipe (dest : pick r s edge)
      (work : if shortcutPair r s then Bypass r s edge n else Work r s edge n)
      (rest : Uncapped finish pick s k rooms)
      (clock : n + transfer r + k ≤ ticks) : Uncapped finish pick r ticks (r::rooms)

/-- Supply the older model with a smaller camera witness when
needed. All ordinary records used to make progress are eligible
before the ceiling. For an old lip a smaller camera relaxes the
required return distance. -/
private def cap (r : Room) (e : Nat) :=
  match r with
  | start | retry => min e 1279
  | raised => min e 2559
  | turn => min e 3839
  | pool | final => e

private theorem ordinary (ok : shortcutPair r s = false)
    (dest : Selected r s edge) (work : Work r s edge n) :
    Fence r (cap r edge) ∧ Selected r s (cap r edge) ∧ Work r s (cap r edge) n := by
  refine ⟨by cases r <;> simp [Fence,cap] <;> omega,?_,?_⟩
  · cases r <;> cases s <;>
      simp [shortcutPair,Selected,cap,land,water,address] at ok dest ⊢ <;> omega
  · cases r <;> cases s <;> simp [Work] at work ⊢ <;> try assumption
    rcases work with normal|⟨peak,x,a,b,lip,pos,le,lead,out,back,time⟩|afterLoop
    · exact .inl normal
    · exact .inr (.inl ⟨peak,x,a,b,lip,pos,le,fun h => by
        have := lead h
        simp [cap]
        omega,out,back,time⟩)
    exact .inr (.inr afterLoop)

theorem Uncapped.project (j : Uncapped finish pick r n rooms)
    (stop : ∀ a, finish a → a = final) (read : ∀ a b e, pick a b e → Selected a b e) :
    Journey r n rooms := by
  induction j with
  | axe tile run =>
    obtain rfl := stop _ tile
    exact .axe (edge := 4588) (by decide) (by simp) (by decide) run
  | pipe dest work _ clock ih =>
    have selected := read _ _ _ dest
    split at work
    · exact .skip selected work ih clock
    · rename_i normal
      obtain ⟨limit,p,w⟩ := ordinary (by simpa using normal) selected work
      exact .pipe limit p w ih clock

private theorem regular (dest : Selected r s e) (limit : Fence r e) :
    shortcutPair r s = false := by
  have normal := order dest limit
  cases r <;> cases s <;> simp [shortcutPair] at normal ⊢

theorem uncapped_of_journey (j : Journey r n rooms) (tile : finish final)
    (read : ∀ a b e, Selected a b e → pick a b e) : Uncapped finish pick r n rooms := by
  induction j with
  | axe land limit marker run =>
    rename_i r _ _
    have eq : r = final := by
      cases r <;> simp [Fence] at land limit ⊢ <;> omega
    subst r
    exact .axe tile run
  | pipe limit dest work _ clock ih =>
    refine .pipe (read _ _ _ dest) ?_ ih clock
    simpa only [regular dest limit, Bool.false_eq_true, ↓reduceIte] using work
  | skip dest b _ clock ih =>
    refine .pipe (read _ _ _ dest) ?_ ih clock
    have yes : ∀ ⦃a b e m⦄, Bypass a b e m → shortcutPair a b = true := by
      intros a b e m path
      cases path <;> rfl
    rw [ite_eq_left (yes b)]
    exact b

/-- A camera beyond every castle record still admits a regular
transfer. A shortcut to the pool there has to pay its movement cost. -/
example : Selected start raised 5000 ∧ Work start raised 5000 524 ∧
    Selected start pool 5000 ∧ ¬ Bypass start pool 5000 1326 := by
  refine ⟨⟨1328,by decide,by decide⟩,loop_ref,⟨3648,by decide,by decide⟩,?_⟩
  intro b
  have := bypass_cost (edge := 5000) ⟨3648,by decide,by decide⟩ b
  contradiction

end Speedrun.Warps.CastlePath
#print axioms Speedrun.Warps.CastlePath.Uncapped.project
#print axioms Speedrun.Warps.CastlePath.uncapped_of_journey
