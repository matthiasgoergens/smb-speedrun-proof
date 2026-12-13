import Speedrun.ClearCPU
import Speedrun.JumpEngine
import Speedrun.Continue

namespace Speedrun.Warps.WorldWrites
open TimerWrites

def tracked (a : Nat) := a == 0x75f || a == 0x766 || a == 0x7fc || a == 0x7fd

/-- Bounds on X or Y for the indicated base addresses, including mirrors. -/
def cap (a : Nat) : Nat :=
  if a < 0x660 then 256
  else if a < 0x700 then 99
  else if a == 0x75a || a == 0x761 then 7
  else if a < 0x780 then 21
  else if a < 0x7d0 then 76
  else if a < 0x7dd then 37
  else if a ≤ 0x7fd then 31
  else 256

def site (pc w : Nat) :=
  match pc with
  | 0x830e => w == 0x075f8d
  | 0x8311 => w == 0x07668d
  | 0x8478 => w == 0x075fee
  | 0x8493 => w == 0x07fc8d
  | 0x9254 => w == 0x07fd8d
  | 0x929e => w == 0x075a9d
  | 0x92a2 => w == 0x07619d
  | 0xa61d => w == 0x07666e
  | 0xdf26 => w == 0x075f8c
  | _ => false

def near (base hi a : Nat) :=
  base ≤ a && a-base ≤ hi && a-base < cap base

def review (pc w : Nat) :=
  match width (w%256) with
  | none => true
  | some hi =>
    let nearByte := near (w/256%2048) hi
    w/256 ≥ 8192 || !(nearByte 0x75f || nearByte 0x766 ||
      nearByte 0x7fc || nearByte 0x7fd) || site pc w

def physical (base k : Nat) := (base+k)%65536%2048

theorem locations (ok : auditPages review 0x8000 ps = true)
    (read : fetch ps i = some w) (mode : width (w%256) = some hi)
    (index : k ≤ hi) (bounded : w/256 < 8192 → k < cap (w/256%2048))
    (ram : (w/256+k)%65536 < 8192) (hit : tracked (physical (w/256) k) = true) :
    site (0x8000+i) w = true := by
  have byte : hi ≤ 255 := by
    unfold width at mode
    split at mode <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega
  have size := small read
  simp only [tracked, Bool.or_eq_true, beq_iff_eq, physical] at hit
  have low : w/256 < 8192 := by omega
  have nearHit (a : Nat) (high : 255 < a)
      (eq : (w/256+k)%65536%2048 = a) : near (w/256%2048) hi a = true := by
    have diff : a-w/256%2048 = k := by omega
    simp [near,diff,index,bounded low,show w/256%2048 ≤ a by omega]
  have result := verified ok read
  simp only [review,mode,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',
    Bool.or_eq_false_iff] at result
  rcases result with (large|far)|done
  · omega
  · rcases hit with ((h|h)|h)|h <;> simp [nearHit _ (by decide) h] at far
  exact done

open Speedrun.Warps.Continue WorldStore Speedrun.Selector

/-- Permit destinations from *any* consecutive pair of PRG bytes,
including vectors, direct operands and unaligned jump table entries.
For a normal return use the fall-through of the original JSR.
For RTI use the interrupted instruction's original incoming edge. -/
def branchTarget (pc w : Nat) :=
  (pc + 2 + 65536 + ((w/256%256 + 128)%256) - 128)%65536

/-- Include the predecessor chain of JMP ($1EB5), plus JMP ($04F0)
and the apparent world writer. -/
def forbidden := [0xa61d,0xddc7,0xd8bf,0xd8bc,0xd8ba,0xd8b8]
def avoid (pc : Nat) := !forbidden.contains pc

/-- Restrict lengths only for opcodes needed by the backwards check.
The other opcodes get every length between one and three. -/
def lengthOK (op n : Nat) : Bool :=
  match op with
  | 0x31 | 0xc0 | 0xf0 | 0xb0 | 0x15 | 0x71 | 0xc9 | 0xd0 => n == 2
  | 0x20 | 0xad | 0x4e | 0x39 => n == 3
  | 0x0f | 0x07 | 0x42 => false
  | _ => true

inductive Incoming (ps : List Nat) : Nat → Prop where
  | engine (jump : JumpEngine.Reaches ps dest) : Incoming ps dest
  | pair (read : fetch ps i = some w) : Incoming ps (w%65536)
  | branch (read : fetch ps i = some w) (op : w%32 = 16) :
      Incoming ps (branchTarget (0x8000+i) w)
  | next (prev : Incoming ps (0x8000+i)) (read : fetch ps i = some w) (size : 1 ≤ n ∧ n ≤ 3)
      (length : lengthOK (w%256) n = true) : Incoming ps (0x8000+i+n)
  | ram (prev : Incoming ps (0x8000+i)) (read : fetch ps i = some w)
      (op : w%256 = 0x6c) (internal : w/256 < 0x2000)
      (other : 0x8000+i ≠ 0x8e16) : Incoming ps dest

def targets (pc w : Nat) :=
  avoid (w%65536) && (w%32 != 16 || avoid (branchTarget pc w)) &&
    (w%256 != 0x6c || 0x2000 ≤ w/256 || pc == 0x8e16 || !avoid pc)

def before (ps : List Nat) (dest n : Nat) :=
  match fetch ps (dest-n-0x8000) with
  | none => false
  | some w => !lengthOK (w%256) n || !avoid (dest-n)

def closed (ps : List Nat) :=
  forbidden.all (fun dest => [1,2,3].all (before ps dest))

theorem excludes (calls : auditPages (JumpEngine.checkCall avoid ps) 0x8000 ps = true)
    (engine : JumpEngine.Engine (imageCode ps)) (ok : auditPages targets 0x8000 ps = true)
    (localBytes : closed ps = true) (edge : Incoming ps pc) : avoid pc = true := by
  induction edge with
  | engine jump => exact JumpEngine.safe calls engine jump
  | pair read => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (verified ok read)).1).1
  | branch read op =>
    have h := verified ok read
    simp [targets,op] at h
    exact h.1.2
  | @next i w n prev read size length ih =>
    apply Classical.byContradiction
    intro fail
    have member : 0x8000+i+n ∈ forbidden := by simpa [avoid] using fail
    have test := List.all_eq_true.mp (List.all_eq_true.mp localBytes _ member) n
      (by simp; omega)
    simp [before,read,length,ih] at test
  | ram prev read op internal other ih =>
    have h := verified ok read
    simp [targets,op,Nat.not_le.mpr internal,other,ih] at h

def Isolated (ps : List Nat) := ∀ ⦃pc⦄, Incoming ps pc → pc ≠ 0xa61d

/-- A documented absolute RAM write in cartridge code. -/
structure Store (ps : List Nat) (pc dest : Nat) : Prop where
  fetched : ∃ i w hi k, pc = 0x8000+i ∧ fetch ps i = some w ∧
    width (w%256) = some hi ∧ k ≤ hi ∧
    (w/256 < 8192 → k < cap (w/256%2048)) ∧
    (w/256+k)%65536 < 8192 ∧ dest = physical (w/256) k
  monitored : tracked dest = true
  edge : Incoming ps pc

def advanceSite (pc : Nat) := pc == 0x8478 || pc == 0xdf26

def copySite (pc : Nat) :=
  pc == 0x830e || pc == 0x8311 || pc == 0x9254 || pc == 0x929e || pc == 0x92a2

theorem writers (isolates : Isolated ps) (ok : auditPages review 0x8000 ps = true) (s : Store ps pc dest) :
    advanceSite pc = true ∨ copySite pc = true ∨ pc = 0x8493 := by
  obtain ⟨⟨i,w,hi,k,rfl,read,mode,index,bounded,ram,rfl⟩,hit,edge⟩ := s
  have aligned := isolates edge
  have actual := locations ok read mode index bounded ram hit
  unfold site at actual
  split at actual <;> simp_all only [advanceSite,copySite,beq_self_eq_true,
    Bool.true_or,Bool.or_true,or_true,true_or, Bool.false_eq_true]
  exact (aligned rfl).elim

theorem menuWriter (ok : auditPages review 0x8000 ps = true)
    (s : Store ps pc 0x7fc) : pc = 0x8493 := by
  obtain ⟨⟨i,w,hi,k,rfl,read,mode,index,bounded,ram,dest⟩,hit,edge⟩ := s
  have actual := locations ok read mode index bounded ram (dest ▸ hit)
  unfold site at actual
  split at actual <;> first | assumption | contradiction | skip
  all_goals
    have := eq_of_beq actual
    subst w
    simp [width] at mode
    subst hi
    simp [cap] at bounded
    simp [physical] at dest
    omega

/-- Associate each advance with its own entry and exit in the ROM. -/
inductive Action (prg : ROM) (source : Nat → Nat → Nat → Prop) :
    Nat → Nat → Nat → Nat → Prop where
  | castle (s : CPU) (b : Byte) (stored : Result prg (.call 0x847b 0x9c03) 11 0x8461 s b) :
      Action prg source 0x8478 ((s.ram 0x75f).toNat+1) (b.toNat+1) 0
  | pipe (s : CPU) (b : Byte) (control : source w edge v)
      (stored : Result prg (.before 0xdf29) 18 0xdf0c (s.store 0x6d6 (BitVec.ofNat 8 v)) b) :
      Action prg source 0xdf26 w (b.toNat+1) edge

theorem action (h : Action prg source pc w u e) : Change prg source w u e := by
  cases h with
  | castle s b stored => exact .castle s b stored
  | pipe s b control stored => exact .pipe s b control stored

/-- Local assumptions about entries to the recognised routines.
For a copy, allow *any* earlier world as the source. For advances
use the ROM change relation with the source player's actual byte.
Allow arbitrary output if the end-game branch is reached early. -/
structure Effects (rom prg : ROM) (source : Nat → Nat → Nat → Prop)
    (pc : Nat) (a b : Account) : Prop where
  change : advanceSite pc = true → ∃ e, Action prg source pc a.world b.world e ∧ b = a.advance b.id e
  copy : copySite pc = true → b = a
  gate : pc = 0x8493 → ∃ s, a.world ≠ 8 ∧
    (a.world = 36 → MinusExit rom s) ∧ endGame rom s a.id = true

def reset (ps : List Nat) (dest : Nat) (a : Account) (s : CPU) (x b : Byte) :=
  let u := s.store dest a.id
  ∀ test : Byte → Bool, execute (imageCode ps) (.rtsX 255)
    (fun t => test (t.ram dest)) (RoomClear.count s.y) 0x90cc u x [] = test b

def cleared (dest : Nat) (a : Account) (y b : Byte) :=
  if dest ≤ 0x700+y.toNat then {fresh with id := b} else {a with id := b}

theorem clearing (loop : RoomClear.loop (imageCode ps) = true)
    (high : 0x700 ≤ dest) (h : reset ps dest a s x b) :
    cleared dest a s.y b = fresh ∨ cleared dest a s.y b = a := by
  have eq := h (fun v => v == b)
  erw [RoomClear.arbitraryY loop _ (s.store dest a.id) x] at eq
  simp only [CPU.store,RoomClear.pageSeven _ _ _ high,↓reduceIte,beq_self_eq_true,
    beq_iff_eq] at eq
  unfold cleared
  split <;> split at eq <;> first | contradiction | subst b; simp [fresh]

/-- Cold power-on after the two PPU waits. Fix only the first
score digit read by the start-up check. -/
def entry (ps : List Nat) (s : CPU) (test : Byte → Bool) :=
  execute (imageCode ps) (.call 0x802b 0x90cc) (fun t => test t.y)
    40 0x8014 (s.store 0x7dc 255) 0 []

def Cold (ps : List Nat) := ∀ s test, entry ps s test = test 254

def boot (ps : List Nat) (dest : Nat) (b : Byte) :=
  tracked dest = true ∧ ∃ (s u : CPU) (x : Byte), entry ps s (fun y => y == u.y) = true ∧
    ∀ test : Byte → Bool, execute (imageCode ps) (.rtsX 255)
      (fun t => test (t.ram dest)) (RoomClear.count u.y) 0x90cc u x [] = test b

theorem boot_iff (loop : RoomClear.loop (imageCode ps) = true) (cold : Cold ps) :
    boot ps dest b ↔ tracked dest = true ∧ b = 0 := by
  have result (hit : tracked dest = true) (u : CPU) (x : Byte) (y : u.y = 254)
      (test : Byte → Bool) : execute (imageCode ps) (.rtsX 255)
      (fun t => test (t.ram dest)) (RoomClear.count u.y) 0x90cc u x [] = test 0 := by
    simp only [tracked,Bool.or_eq_true,beq_iff_eq] at hit
    have high : 0x700 ≤ dest := by omega
    have below : dest ≤ 0x700+u.y.toNat := by rw [y]; change dest ≤ 2046; omega
    rw [RoomClear.arbitraryY loop]
    simp only [RoomClear.pageSeven _ _ _ high,below,↓reduceIte]
  constructor
  · rintro ⟨hit,s,u,x,init,done⟩
    rw [cold] at init
    have eq := done (fun v => v == b)
    rw [result hit u x (eq_of_beq init).symm (fun v => v == b)] at eq
    exact ⟨hit,(eq_of_beq (eq.trans (beq_self_eq_true b))).symm⟩
  rintro ⟨hit,rfl⟩
  let s : CPU := ⟨fun _ => 0,0,254,false,false,false⟩
  exact ⟨hit,s,s,5,(cold s _).trans rfl,result hit s 5 rfl⟩

/-- A backwards slice of the writes to a single byte. Keep one
predecessor, possibly from before a swap or a reset. Each dependency
must have its own finite derivation. No chronological order between
the two players' visits is needed. -/
inductive Origin (ps : List Nat) (rom prg : ROM) (source : Nat → Nat → Nat → Prop) :
    Nat → Account → Prop where
  | clear (started : boot ps dest b) : Origin ps rom prg source dest {fresh with id := b}
  | indirect (prior : Origin ps rom prg source dest a) (high : 0x700 ≤ dest)
      (cpu : reset ps dest a s x b) : Origin ps rom prg source dest (cleared dest a s.y b)
  | absolute (prior : Origin ps rom prg source src a) (store : Store ps pc dest)
      (localCode : Effects rom prg source pc a b) : Origin ps rom prg source dest b
  | menu (prior : Origin ps rom prg source 0x7fc a) (s : CPU)
      (gate : run rom (.before 0x8271) (fun _ => true) 3 0x826c (s.store 0x7fc a.id) = true) :
      Origin ps rom prg source dest any

theorem valid (isolates : Isolated ps) (ok : auditPages review 0x8000 ps = true) (loop : RoomClear.loop (imageCode ps) = true)
    (cold : Cold ps) (code : Code rom)
    (sound : Sound (Change prg source)) (h : Origin ps rom prg source src a) : Valid (Change prg source) a ∧ (src = 0x7fc → a = fresh) := by
  induction h with
  | clear started =>
    rw [((boot_iff loop cold).mp started).2]
    exact ⟨start,fun _ => rfl⟩
  | indirect _ high cpu ih =>
    rcases clearing loop high cpu with zero|same
    · rw [zero]; exact ⟨start,fun _ => rfl⟩
    rw [same]; exact ih
  | menu _ s gate ih =>
    rw [ih.2 rfl] at gate
    exact Bool.noConfusion ((code.locked s).symm.trans gate)
  | @absolute src a pc dest b prior store localCode ih =>
    have denied (unlock : pc = 0x8493) : False := by
      obtain ⟨s,early,exit,won⟩ := localCode.gate unlock
      have lower : 8 ≤ a.world := Nat.succ_le_succ (code.final s _ won)
      have upper := ih.1.1
      exact code.waterClosed s (exit (by omega))
    refine ⟨?_,fun eq => (denied (menuWriter ok (eq ▸ store))).elim⟩
    rcases writers isolates ok store with progress|copy|unlock
    · obtain ⟨e,event,eq⟩ := localCode.change progress
      exact eq.symm ▸ extend sound ih.1 (action event)
    · rw [localCode.copy copy]
      exact ih.1
    exact (denied unlock).elim

def Finish (ps : List Nat) (rom prg : ROM) (source : Nat → Nat → Nat → Prop) (ws es : List Nat) :=
  ∃ a, Origin ps rom prg source 0x75f a ∧ a.world = 8 ∧ ws = a.worlds ++ [8] ∧ es = a.scroll

theorem project (isolates : Isolated ps) (ok : auditPages review 0x8000 ps = true) (loop : RoomClear.loop (imageCode ps) = true)
    (cold : Cold ps) (code : Code rom)
    (sound : Sound (Change prg source)) (h : Finish ps rom prg source ws es) : Log (Change prg source) 1 ws es := by
  obtain ⟨a,p,last,rfl,rfl⟩ := h
  have suffix : Log (Change prg source) a.world [8] [] := last.symm ▸ Log.axe
  simpa using (valid isolates ok loop cold code sound p).1.2 _ _ suffix

-- $8F75 uses STA $07D7,Y. The first excluded value aliases the gate.
example : cap 0x7d7 = 37 ∧ physical 0x7d7 36 = 0x7fb ∧
    physical 0x7d7 37 = 0x7fc ∧ physical 0x7d7 38 = 0x7fd := by decide

#print axioms locations
#print axioms menuWriter
#print axioms clearing
#print axioms project

end Speedrun.Warps.WorldWrites
