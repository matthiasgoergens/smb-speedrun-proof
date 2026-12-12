import Speedrun.Retry
import Speedrun.LateWorlds

namespace Speedrun.Warps.Chronology
open Speedrun.Selector Speedrun.Warps.Continue WorldStore

structure Tables where
  maze : ROM
  three : WorldThree.Layout
  late : Option LateWorlds.Layout

def Tables.Valid (l : Tables) :=
  WorldThree.Valid l.three ∧ ∀ rooms, l.late = some rooms →
    LateWorlds.Valid rooms ∧ Maze.Code l.maze rooms.seven.castle

/-- Elapsed frames already needed to reach first control. The
initial World 1 account starts at power-on. -/
def reserve (layout : Tables) (w : Nat) (past : List Nat) : Nat :=
  match w with
  | 2 | 3 | 5 => 3132
  | 6 => if layout.late.isSome then 4923 else 3132
  | 7 => if layout.late.isSome then 6561 else 3132
  | 4 => if past = [1] then 3979 else 6602
  | 8 => if past = [1,4] then 7931 else 9184
  | _ => 0

/-- Close an episode at first control of the receiving world.
On the direct prefix use the individual clock witnesses. Elsewhere
allow World 2 and 3-1 for free. Choose one tariff for Worlds 5–7. -/
def Leg (rom : ROM) (layout : Tables) (w : Nat) (past : List Nat)
    (dest frames losses : Nat) : Prop :=
  match w with
  | 1 => if dest = 4 then
      ∃ n, Retry.Schedule rom [.boot,.one,.tunnel] n losses ∧ 3+n ≤ frames
    else losses = 0 ∧ Pays 1 frames
  | 3 => losses = 0 ∧ WorldThree.Visit layout.three 74 frames
  | 4 => if past = [1] ∧ dest = 8 then
      ∃ n, Retry.Schedule rom [.four,.roof] n losses ∧ n ≤ frames
    else losses = 0 ∧ Paid (freeCastle 4) frames
  | 5 => losses = 0 ∧ ∀ l, layout.late = some l → LateWorlds.Visit 5 l.five 256 frames
  | 6 => losses = 0 ∧ ∀ l, layout.late = some l → LateWorlds.Visit 6 l.six 256 frames
  | 7 => losses = 0 ∧ match layout.late with
      | none => Paid (bill 7) frames
      | some l => LateWorlds.VisitVia 7 l.seven (Maze.Clear layout.maze l.seven.castle) 256 frames
  | _ => losses = 0

theorem advance (safe : Retry.Code rom) (markers : Tables.Valid layout)
    (root : w = 1 → past = []) (hop : Hop w dest) (leg : Leg rom layout w past dest frames k) :
    reserve layout dest (past ++ [w]) + 13*k ≤ reserve layout w past + frames := by
  cases hop with
  | one h =>
    rw [root rfl] at leg ⊢
    simp only [Leg] at leg
    split at leg
    · subst dest
      obtain ⟨n,path,time⟩ := leg
      have price : 3976 + 13*k ≤ n := Retry.bound safe path
      simp [reserve]
      omega
    obtain ⟨rfl,pay⟩ := leg
    have price : 3132 ≤ frames := by
      rcases pay with p | ⟨_,p⟩
      · exact paid_lower p
      · exact Nat.le_trans (by decide +kernel) (paid_lower p)
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [reserve] <;> omega
  | three =>
    obtain ⟨rfl,visit⟩ := leg
    have := WorldThree.visit_bound markers.1 visit
    simp [reserve]
    split <;> omega
  | four h =>
    simp only [Leg] at leg
    split at leg
    · rename_i direct
      obtain ⟨rfl,rfl⟩ := direct
      obtain ⟨n,path,time⟩ := leg
      have price : 3952 + 13*k ≤ n := Retry.bound safe path
      simp [reserve]
      omega
    rename_i off
    obtain ⟨rfl,p⟩ := leg
    have price : 2582 ≤ frames := paid_lower p
    simp at h
    by_cases same : past = [1] <;>
      rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [reserve,same] at off ⊢ <;> first | omega | split <;> omega
  | five =>
    obtain ⟨rfl,p⟩ := leg
    cases h : layout.late with
    | none => simp [reserve,h]
    | some l =>
      have := (LateWorlds.prices (markers.2 l h).1).1 (p l h)
      simp [reserve,h]
      omega
  | six =>
    obtain ⟨rfl,p⟩ := leg
    cases h : layout.late with
    | none => simp [reserve,h]
    | some l =>
      have := (LateWorlds.prices (markers.2 l h).1).2.1 (p l h)
      simp [reserve,h]
      omega
  | seven =>
    obtain ⟨rfl,p⟩ := leg
    cases h : layout.late with
    | none =>
      simp only [h] at p
      have price : 6632 ≤ frames := paid_lower p
      simp [reserve,h]
      split <;> omega
    | some l =>
      simp only [h] at p
      obtain ⟨ok,code⟩ := markers.2 l h
      have := (LateWorlds.prices ok).2.2 (LateWorlds.throughMaze ok code p)
      simp [reserve,h]
      split <;> omega
  | _ => simp [Leg] at leg; simp [reserve,leg]

/-- World 8 receives a coarse clock after a detour. Count three
entry cards from 8-2 through 8-4, then the final castle. -/
def Last (rom : ROM) (castle : Nat → Prop) (past : List Nat) (frames k : Nat) :=
  ∃ n last, castle last ∧
    if past = [1,4] then
      ∃ j t wait losses, Retry.Schedule rom [.eight,.bullet,.hammer] n j ∧
        Retry.Attempts rom 8 4 40 40 t wait losses ∧
        n+t+wait+last ≤ frames ∧ k = j+losses
    else Paid (freeCastle 8) n ∧ n+last ≤ frames ∧ k = 0

theorem finish (layout : Tables) (safe : Retry.Code rom) (lower : ∀ t, castle t → 2644 ≤ t)
    (leg : Last rom castle past frames k) :
    (if past = [1,4] then 17865 else 18372) + 13*k ≤ reserve layout 8 past + frames := by
  obtain ⟨n,last,path,price⟩ := leg
  have := lower last path
  simp only [reserve]
  split at price <;> rename_i route <;> simp only [route,↓reduceIte]
  · obtain ⟨j,t,wait,losses,schedule,attempts,time,rfl⟩ := price
    have base : 7290 + 13*j ≤ n := Retry.bound safe schedule
    have := Retry.progress safe .castle attempts
    omega
  obtain ⟨pay,time,rfl⟩ := price
  have base : 6544 ≤ n := paid_lower pay
  omega

/-- The indices after the accounts are the two players' unspent
frames, total elapsed time and the number of losses charged by
completed schedules. Saving records a world, never unspent time. -/
inductive Play (rom : ROM) (layout : Tables) (step : Nat → Nat → Nat → Prop) :
    Slots Account → Nat → Nat → Nat → Nat → Prop where
  | boot : Play rom layout step ⟨fresh,fresh,fresh⟩ 0 0 0 0
  | spend (prev : Play rom layout step v a b t k) (n : Nat) :
      Play rom layout step v (a+n) b (t+n) k
  | reset (prev : Play rom layout step v a b t k) :
      Play rom layout step ⟨fresh,fresh,v.saved⟩ 0 0 t k
  | clear (prev : Play rom layout step v a b t k) :
      Play rom layout step ⟨v.player,v.other,fresh⟩ a b t k
  | progress (prev : Play rom layout step v a b t k) (id : Byte)
      (event : step v.player.world (id.toNat+1) e)
      (leg : Leg rom layout v.player.world v.player.worlds (id.toNat+1) a j) :
      Play rom layout step ⟨v.player.advance id e,v.other,v.saved⟩ 0 b t (k+j)
  | move (prev : Play rom layout step v a b t k) (op : Op) (s : CPU) (out : Slots Byte)
      (cpu : ∀ test, executeOp rom op (fill s (ids v)) test = test out) :
      Play rom layout step (retag (copy op s v) out)
        (copy op s ⟨a,b,0⟩).player (copy op s ⟨a,b,0⟩).other t k
  | unlock (prev : Play rom layout step v a b t k) (s : CPU) (early : v.player.world ≠ 8)
      (exit : v.player.world = 36 → MinusExit rom s)
      (won : endGame rom s v.player.id = true) : Play rom layout step any x y z j
  | select (prev : Play rom layout step v a b t k) (s : CPU) (gate : selectGate rom s = true) :
      Play rom layout step any x y z j

variable {step : Nat → Nat → Nat → Prop}

theorem erase (p : Play rom layout step v a b t k) : Run rom step v := by
  induction p with
  | boot => exact .boot
  | spend _ _ ih => exact ih
  | reset _ ih => exact .reset ih
  | clear _ ih => exact .clear ih
  | progress _ id event _ ih => exact .progress ih id event
  | move _ op s out cpu ih => exact .move ih op s out cpu
  | unlock _ s early exit won ih => exact .unlock ih s early exit won
  | select _ s gate ih => exact .select ih s gate

/-- Every stored prefix has enough time even after reserving both
players' unfinished episodes and *all* billed retry margins. -/
def Enough (layout : Tables) (a : Account) (used t : Nat) :=
  (a.world = 1 → a.worlds = []) ∧ reserve layout a.world a.worlds + used ≤ t

theorem initial (h : used ≤ t) : Enough layout fresh used t := ⟨fun _ => rfl,by simpa [fresh,Account.world,reserve]⟩

theorem reduce (h : Enough layout x used t) (le : n ≤ used) : Enough layout x n t :=
  ⟨h.1, Nat.le_trans (Nat.add_le_add_left le _) h.2⟩

private theorem noReturn (h : Hop w v) : v ≠ 1 := by
  cases h with
  | one h | four h => simp at h; omega
  | _ => decide

private theorem charged (safe : Retry.Code rom) (leg : Leg rom layout w past dest a j) : 13*j ≤ a := by
  unfold Leg at leg
  split at leg
  · split at leg
    · obtain ⟨n,path,time⟩ := leg
      have := Retry.bound safe path
      omega
    · simp [leg.1]
  · simp [leg.1]
  · split at leg
    · obtain ⟨n,path,time⟩ := leg
      have := Retry.bound safe path
      omega
    · simp [leg.1]
  · simp [leg.1]
  · simp [leg.1]
  · simp [leg.1]
  · simp [leg]

theorem funded (safe : Retry.Code rom) (markers : Tables.Valid layout)
    (code : Continue.Code rom) (ok : Sound step) (p : Play rom layout step v a b t k) :
    Enough layout v.player (a+b+13*k) t ∧ Enough layout v.other (a+b+13*k) t ∧ Enough layout v.saved (a+b+13*k) t := by
  induction p with
  | boot => exact ⟨initial (by decide),initial (by decide),initial (by decide)⟩
  | spend _ n ih =>
    simp only [Enough] at *
    exact ⟨⟨ih.1.1,by omega⟩,⟨ih.2.1.1,by omega⟩,ih.2.2.1,by omega⟩
  | reset _ ih =>
    have := ih.1.2
    exact ⟨initial (by omega),initial (by omega),reduce ih.2.2 (by omega)⟩
  | clear _ ih =>
    have := ih.1.2
    exact ⟨ih.1,ih.2.1,initial (by omega)⟩
  | progress _ id event leg ih =>
    have hop := (ok event).1
    have price := advance safe markers ih.1.1 hop leg
    have := ih.1.2
    have := charged safe leg
    refine ⟨⟨fun bad => (noReturn hop bad).elim,?_⟩,reduce ih.2.1 (by omega),reduce ih.2.2 (by omega)⟩
    · change reserve layout (id.toNat+1) _ + _ ≤ _
      simp only [Account.advance]
      omega
  | unlock prev s early exit won _ =>
    have lower := code.final s _ won
    have upper := (valid ok code (erase prev)).1.1
    unfold Account.world at upper early
    exact (code.waterClosed s (exit (by unfold Account.world; omega))).elim
  | select _ s gate _ => rw [code.locked] at gate; contradiction
  | move _ op s out cpu ih =>
    have h := cpu (fun x => decide (x = out))
    rw [code.transfer] at h
    simp at h
    subst out
    rw [retag_copy]
    cases op with
    | save => exact ⟨ih.1,ih.2.1,ih.1⟩
    | resume => exact ⟨reduce ih.2.2 (by simp [copy]),
        reduce ih.2.2 (by simp [copy]),reduce ih.2.2 (by simp [copy])⟩
    | swap =>
      simp only [copy]
      split
      · simp only [Nat.add_comm]
        exact ⟨ih.2.1,ih.1,ih.2.2⟩
      exact ih

def Model (rom : ROM) (layout : Tables) (step : Nat → Nat → Nat → Prop)
    (castle : Nat → Prop) (ws es : List Nat) (frames losses : Nat) :=
  ∃ v a b k j, Play rom layout step v a b frames k ∧
    v.player.world = 8 ∧ ws = v.player.worlds ++ [8] ∧ es = v.player.scroll ∧
    Last rom castle v.player.worlds a j ∧ losses = k+j

theorem minimum (safe : Retry.Code rom) (markers : Tables.Valid layout)
    (code : Continue.Code rom) (ok : Sound step) (lower : ∀ t, castle t → 2644 ≤ t)
    (run : Model rom layout step castle ws es frames losses) :
    Log step 1 ws es ∧ (if ws = target then 17865 else 18372) + 13*losses ≤ frames := by
  obtain ⟨v,a,b,k,j,p,last,rfl,rfl,leg,rfl⟩ := run
  have h := (funded safe markers code ok p).1.2
  rw [last] at h
  have price := finish layout safe lower leg
  refine ⟨Continue.project ok code ⟨v,erase p,last,rfl,rfl⟩,?_⟩
  simp only [show target = [1,4] ++ [8] by rfl,List.append_cancel_right_eq]
  omega

open DrawClock

private theorem atPrice (h : Timed (ss.map Interval.price) ss) (mem : i ∈ ss) :
    Project i.price i := by
  induction ss with
  | nil => contradiction
  | cons x xs ih =>
    cases h with
    | cons part rest =>
      rcases List.mem_cons.mp mem with rfl | later
      · exact part
      exact ih rest later

private theorem part (mem : i ∈ course) : Project i.price i := by
  obtain ⟨xs,legs,total⟩ := witness
  rcases audit legs with rfl | late
  · exact atPrice legs mem
  rw [total] at late
  exact (Nat.lt_irrefl 15218 late).elim

/-- Realise both optimal time budgets with consecutive episodes.
Arbitrary additional frames may be spent in World 8. -/
theorem reference (one : step 1 4 x) (four : step 4 8 y) (last : castle 2644)
    (slack : Nat) : Model rom layout step castle target [x,y] (17865+slack) 0 := by
  have first : Leg rom layout 1 [] 4 3979 0 := by
    change ∃ n, Retry.Schedule rom [.boot,.one,.tunnel] n 0 ∧ 3+n ≤ 3979
    exact ⟨_,.ordinary (part (i := .boot) (by decide))
      (.ordinary (part (i := .one) (by decide))
      (.ordinary (part (i := .tunnel) (by decide)) .nil)),by decide⟩
  have second : Leg rom layout 4 [1] 8 3952 0 := by
    change ∃ n, Retry.Schedule rom [.four,.roof] n 0 ∧ n ≤ 3952
    exact ⟨_,.ordinary (part (i := .four) (by decide))
      (.ordinary (part (i := .roof) (by decide)) .nil),by decide⟩
  have final : Last rom castle [1,4] (9934+slack) 0 := by
    refine ⟨7290,2644,last,?_⟩
    simp only [↓reduceIte]
    refine ⟨0,0,0,0,?_,.done (cruise (by decide)),by omega,rfl⟩
    exact .ordinary (part (i := .eight) (by decide))
      (.ordinary (part (i := .bullet) (by decide))
      (.ordinary (part (i := .hammer) (by decide)) .nil))
  have a := Play.progress (rom := rom) (layout := layout) (step := step)
    (e := x) (.spend .boot 3979) 3 one first
  have b := Play.progress (e := y) (.spend a 3952) 7 four second
  rw [show 17865+slack = (3979+3952)+(9934+slack) by omega]
  exact ⟨_,_,_,_,0,.spend b (9934+slack),rfl,rfl,rfl,by rw [Nat.zero_add]; exact final,rfl⟩

end Speedrun.Warps.Chronology
