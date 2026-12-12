import Speedrun.LegClock
import Speedrun.FirstHop

namespace Speedrun.Warps.DrawClock

/-- From an initial timer phase and random word, count elapsed frames,
enabled timer updates and missed shifts. A freeze still rotates the
random register. Both kinds of delay may occur anywhere. -/
inductive Trace (step : Nat → Nat → Prop) (init seed : Nat) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | start : Trace step init seed 0 0 0 init seed
  | miss (prev : Trace step init seed n e m phase w) :
      Trace step init seed (n+1) e (m+1) phase w
  | freeze (prev : Trace step init seed n e m phase w) (rotate : step w v) :
      Trace step init seed (n+1) e m phase v
  | tick (prev : Trace step init seed n e m phase w) (rotate : step w v) :
      Trace step init seed (n+1) (e+1) m (if phase = 0 then 20 else phase-1) v

theorem balance (path : Trace step init seed n e m phase w)
    (code : ∀ a b, step a b → b = Draw.shift a) :
    e + m ≤ n ∧ (e + phase) % 21 = init % 21 ∧ w = Draw.advance seed (n-m) := by
  induction path with
  | start => exact ⟨by decide,by simp,rfl⟩
  | miss _ ih =>
    rw [Nat.add_sub_add_right]
    exact ⟨by omega,ih.2⟩
  | @freeze n e m phase w v prev shift ih =>
    rw [show n+1-m = (n-m)+1 by omega,Draw.add,← ih.2.2]
    exact ⟨by omega,ih.2.1,code _ _ shift⟩
  | @tick n e m phase w v prev shift ih =>
    rw [show n+1-m = (n-m)+1 by omega,Draw.add,← ih.2.2]
    exact ⟨by omega,by split <;> omega,code _ _ shift⟩

/-- Project the pre-castle splits after omitting freezes. Let missed
shifts cover load overhead up to a cap, even if concentrated in a
single level. No per-level random clock phase is prescribed. -/
def Prefix (enabled missed : Nat) :=
  ∃ budget, ∃ d : Direct budget, Covered d ∧ Wall.Tunnel d.runOne ∧
    FourTwo.Rooms d.runFour ∧ budget ≤ 3 + enabled + min missed 35 + d.last

theorem opening (paid : Prefix e m) : 15221 ≤ 3 + e + min m 35 := by
  obtain ⟨_,d,cover,one,four,time⟩ := paid
  have := remaining_budget cover
  have := Wall.split one d.toFour
  have := FourTwo.split four d.toEight
  omega

/-- The split proof does not prescribe a terminal phase. The older
pooled budget remains available for runs without matching cuts. -/
def Entry (e m phase : Nat) := Ledger e m ∨ (Prefix e m ∧ phase = 1)

theorem entry_bound (h : Entry e m phase) (grid : (e + phase) % 21 = 0)
    (valid : phase < 21) :
    (e = 15203 ∧ m = 15 ∧ phase = 1) ∨ 15218 < e + m := by
  rcases h with legs | ⟨paid,rfl⟩
  · have := budget legs
    omega
  have := opening paid
  omega

theorem valid_phase (h : Trace step init seed n e m phase w)
    (start : init < 21) : phase < 21 := by
  induction h with
  | start => exact start
  | tick _ _ ih => split <;> omega
  | miss _ ih | freeze _ _ ih => exact ih

/-- Only the earliest axe schedule needs a draw argument. The
first trace ends at 8-4 control, the second at final room control.
Transfer prices include one missed edge per pipe. Reserve the
minimum 278-tick axe room when pricing the preceding rooms. -/
def Schedule (step : Nat → Nat → Prop) (spawn draw : Nat) :=
  ∃ a e m p w b f l phase v rooms c k finish word post,
    Trace step 0 0xa500 a e m p w ∧ Entry e m p ∧
    Trace step p w b f l phase v ∧ Clears (rooms.length-1) l ∧
    CastlePath.Journey .start (f + (rooms.length-1) + 278) rooms ∧
    Trace step phase v c (spawn+4) k finish word ∧ draw = word%256 ∧
    CastleRuns.Axe (spawn+4+post) ∧ 3+a+b+c+post ≤ 17865

theorem locked (code : ∀ a b, step a b → b = Draw.shift a)
    (h : Schedule step 168 draw) : draw = 198 := by
  obtain ⟨a,e,m,p,w,b,f,l,phase,v,rooms,c,k,finish,word,post,
    first,paid,second,clears,path,third,rfl,axe,time⟩ := h
  obtain ⟨t1,grid,rfl⟩ := balance first code
  obtain ⟨t2,_,rfl⟩ := balance second code
  obtain ⟨t3,_,rfl⟩ := balance third code
  have before := entry_bound paid grid (valid_phase first (by decide))
  have castle : 2644 ≤ f + (rooms.length-1) + 278 := CastlePath.lower path
  have last := CastleRuns.axe_lower axe
  have count := lost clears
  have order := CastlePath.forced path (by change _ ≤ 2644; omega)
  have pipes : rooms.length = 5 := by rw [order]; rfl
  have shifts : a-m + (b-l) + (c-k) = 17737 := by omega
  rw [← Draw.add,← Draw.add,← Nat.add_assoc,shifts,Draw.state]

private theorem possible (total : ∀ w, w < 65536 → ∃ v, step w v ∧ v < 65536)
    (init seed enabled missed : Nat) (ph : init < 21) (ok : seed < 65536) :
    ∃ phase w, Trace step init seed (enabled+missed) enabled missed phase w ∧
      phase < 21 ∧ w < 65536 := by
  induction missed with
  | succ m ih =>
    obtain ⟨phase,w,path,h,b⟩ := ih
    exact ⟨_,_,.miss path,h,b⟩
  | zero =>
    induction enabled with
    | zero => exact ⟨_,_,.start,ph,ok⟩
    | succ e ih =>
      obtain ⟨phase,w,path,h,b⟩ := ih
      obtain ⟨v,t,k⟩ := total w b
      exact ⟨_,_,.tick path t,by split <;> omega,k⟩

theorem attainable (code : ∀ a b, step a b → b = Draw.shift a)
    (total : ∀ w, w < 65536 → ∃ v, step w v ∧ v < 65536) : Schedule step 168 198 := by
  obtain ⟨p,w,a,h,j⟩ := possible total 0 0xa500 15203 15 (by decide) (by decide)
  have := (balance a code).2.1
  have eq : p = 1 := by omega
  subst p
  obtain ⟨q,v,b,k,l⟩ := possible total 1 w 2362 4 (by decide) j
  obtain ⟨r,u,c,_,_⟩ := possible total q v 172 0 k l
  have path : Schedule step 168 (u%256) := by
    refine ⟨_,_,_,_,_,_,_,_,_,_,CastlePath.itinerary .start,_,_,_,_,106,
      a,?_,b,?_,?_,c,rfl,CastleRuns.axe_ref,by decide⟩
    · exact .inl witness
    · have clear := World11.Transfer.one_stall
      exact .one (.one (.one (.one (.none (m := 0)) clear) clear) clear) clear
    · exact CastlePath.direct CastleRuns.loop_ref CastleRuns.clip_ref CastleRuns.turn_ref
        Swim.optimal.1 CastleRuns.axe_ref (by decide)
  rwa [locked code path] at path

end Speedrun.Warps.DrawClock
#print axioms Speedrun.Warps.DrawClock.locked
#print axioms Speedrun.Warps.DrawClock.attainable
