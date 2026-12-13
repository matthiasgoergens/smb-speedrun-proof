import Speedrun.LandingBreak

namespace Speedrun.Warps.WorldStore
open AnyPercent Skid FreezeSearch

/-- Additional alternatives for the actual segment. The rapid
branches use the same horizontal prefix as the room proof. -/
def BumpEvidence (rom : Selector.ROM) (x : Nat → Int) (s : Nat → World11.Accel.Frame)
    (n a b : Nat) :=
  ContactEvidence rom x a b n ∨ EightCheck rom x a b ∨ EightPassage rom x a b ∨
  Spanned rom x a b ∨ Restarted rom x a b ∨ LandingBreak rom x a b ∨
  FallingRetreat rom x a b n ∨ LinkedRetreat rom x s a b n ∨
  (a = 200 ∧ 120000 ≤ x 201 ∧ x 203 ≤ 120031 ∧
    ((211 ≤ b ∧ 476*256 ≤ x 211 ∧ ∃ y u, EightDrift rom x s y u) ∨
     (212 ≤ b ∧ 477*256 ≤ x 212 ∧ ∃ y u, NineDrift rom x s y u)))

theorem BumpEvidence.excluded (code : DriftCode rom)
    (room : Room x n count) (short : n ≤ 576) (o : Drop.Opening x s)
    (finish : b+21 ≤ n-6) (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (candidate : FourTwo.Contender x a b) (budget : PipeBudget x a b n)
    (fail : ¬ Protected x b) (motion : MotionPrefix x a b)
    (check : BumpEvidence rom x s n a b) : False := by
  rcases check with old | eight | passage | span | restart | landing | fall | jump | ⟨rfl,edge,before,rapid⟩
  · exact old.excluded code.pair code.side code.floor code.brick code.clear
      code.gate code.loop code.column code.gravity code.coin room short o finish camera
      candidate budget fail
  · exact eight.excluded code.toContactCode code.air code.strip code.offset room.start o candidate motion
  · have eight := passage.project code.toContactCode code.air code.strip code.passage o candidate motion
    exact eight.excluded code.toContactCode code.air code.strip code.offset room.start o candidate motion
  · exact span.excluded code room.start o candidate
  · exact restart.excluded code
  · exact landing.excluded code
  · exact fall.excluded code.toContactCode code.air room short candidate o budget camera
  · exact jump.excluded code.toContactCode code.air room short candidate o budget camera
  rcases rapid with ⟨time,far,y,u,path⟩ | ⟨time,far,y,u,path⟩
  · exact (Int.not_lt.mpr far) (path.fromPrefix (.inl rfl) code.toContactCode code.air
      code.strip code.offset room.start o candidate edge motion time before)
  exact (Int.not_lt.mpr far) (path.fromPrefix (.inr rfl) code.toContactCode code.air
    code.strip code.offset room.start o candidate edge motion time before)

/-- Ask only about a bump that occurs in the supplied series. The
conditions are proved from the room and its own camera history. -/
def BumpCheck (rom : Selector.ROM) (x : Nat → Int) (s : Nat → World11.Accel.Frame)
    (n count a b : Nat) :=
  n ≤ 576 → count = 1 → 50 ≤ a → b+21 ≤ n-6 →
    x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 →
    FourTwo.Contender x a b → PipeBudget x a b n → BumpEvidence rom x s n a b

def RecordedRoom (rom : Selector.ROM) (x : Nat → Int) (n : Nat) :=
  ∃ count s, Drop.Opening x s ∧ RoomWith x
    (fun a b ↦ MotionPrefix x a b ∧ BumpCheck rom x s n count a b) n count

theorem RecordedRoom.lower (code : DriftCode rom) (path : RecordedRoom rom x n) : 577 ≤ n := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨count,s,op,room⟩ := path
  have early : n ≤ 576 := by omega
  obtain ⟨one,r,a,b,start,finish,camera,candidate,fail,motion,check⟩ := room.recorded op early
  have budget := pipeBudget r early finish candidate op camera
  exact (check early one start finish camera candidate budget).excluded code r early op
    finish camera candidate budget fail motion

theorem RecordedRoom.ofCoverage
    (room : RoomWith x (MotionPrefix x) n count) (op : Drop.Opening x s)
    (cover : RoomCoverage rom x n count) : RecordedRoom rom x n :=
  ⟨count,s,op,room.mapDrift fun a b motion ↦ ⟨motion,
    fun early one lo hi cam cand budget ↦ .inl (cover early one a b lo hi cam cand budget)⟩⟩

/-- World changes, detours, castle rooms and the roof timing retain
the same assumptions as TimedRun. Only main-room evidence changes. -/
def RunWithRoom (room : (Nat → Int) → Nat → Prop) (step : Nat → Nat → Nat → Prop)
    (ws es : List Nat) (axe : Nat) :=
  Log step 1 ws es ∧
  (ws ≠ target → Charge ws axe ∨ Aggregate.Walk ws axe 4587) ∧
  (ws = target → ∃ (d : Direct axe), ∃ x main roof rooms,
    Covered d ∧ Wall.Tunnel d.runOne ∧ CastlePath.Journey .start d.last rooms ∧
    room x main ∧ (∃ y v t, Roof.Path y v t roof) ∧ main+roof ≤ d.runFour)

theorem RunWithRoom.map (path : RunWithRoom p step ws es axe)
    (f : ∀ x n, p x n → q x n) : RunWithRoom q step ws es axe := by
  refine ⟨path.1,path.2.1,?_⟩
  intro direct
  obtain ⟨d,x,main,roof,rooms,c,t,j,r,e,total⟩ := path.2.2 direct
  exact ⟨d,x,main,roof,rooms,c,t,j,f x main r,e,total⟩

abbrev RecordedRun (rom : Selector.ROM) := RunWithRoom (RecordedRoom rom)

theorem TimedRun.recorded (run : TimedRun rom step ws es axe) : RecordedRun rom step ws es axe := by
  refine ⟨run.1,run.2.1,?_⟩
  intro direct
  obtain ⟨d,x,main,roof,rooms,r⟩ := run.2.2 direct
  obtain ⟨_,_,room,op,cover⟩ := r.path
  exact ⟨d,x,main,roof,rooms,r.covered,r.tunnel,r.castle,
    RecordedRoom.ofCoverage room op cover,r.exit,r.total⟩

theorem recordedOptimal (ok : Sound step) (one : step 1 4 2816) (four : step 4 8 768)
    (code : DriftCode rom) :
    RecordedRun rom step target [2816,768] 17865 ∧
    ∀ ws es axe, RecordedRun rom step ws es axe → 17865 ≤ axe ∧
      (axe = 17865 → ws = target ∧ (∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) ∧
        ∃ (d : Direct axe), ∃ x main roof,
          RecordedRoom rom x main ∧ CastlePath.Journey .start d.last (CastlePath.itinerary .start) ∧
          ExactSplits d ∧ 577 ≤ main ∧ 475 ≤ roof ∧ main+roof ≤ d.runFour ∧ d.runFour ≤ 1072) := by
  refine ⟨(timedOptimal ok one four code.toContactCode).1.recorded,?_⟩
  intro ws es axe run
  by_cases direct : ws = target
  · obtain ⟨d,x,main,roof,rooms,covered,tunnel,castle,record,⟨y,v,t,path⟩,total⟩ := run.2.2 direct
    have a := record.lower code
    have b := Roof.lower path
    obtain ⟨lower,tied⟩ := directSchedule covered tunnel castle (by omega)
    refine ⟨lower,fun tie ↦ ?_⟩
    obtain ⟨clock,rfl⟩ := tied tie
    subst ws
    exact ⟨rfl,run.1.targetEdges ok,d,x,main,roof,record,castle,clock.splits,a,b,total,clock.second.2⟩
  have off : Model step ws es axe := ⟨run.1,run.2.1,fun h ↦ (direct h).elim⟩
  obtain ⟨lower,tie⟩ := minimum ok off
  exact ⟨lower,fun h ↦ (direct (tie h).1).elim⟩

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.RecordedRoom.lower
#print axioms Speedrun.Warps.WorldStore.TimedRun.recorded
#print axioms Speedrun.Warps.WorldStore.recordedOptimal
