import Speedrun.SkidCPU
import Speedrun.SkidReset

namespace Speedrun.Warps.Skid
open Selector

/-- Index zero denotes launch. The other twelve cases cover
Y = 172..175 with vertical speed 0..2 after a head hit. -/
abbrev Phase := Fin 13

def height (phase : Phase) : Byte := BitVec.ofNat 8 (172 + (phase.val-1)/3)

def vertical (phase : Phase) : Byte :=
  if phase.val = 0 then 252 else BitVec.ofNat 8 ((phase.val-1)%3)

/-- A small-player jump from the floor in the first 4-2 wall.
At the head probe, assume the block above has already been used
and the coin to the left of the solid floor is gone. Keep horizontal speed and
force, and all other unspecified memory, arbitrary. -/
def embedded (s : CPU) (pixel : Nat) (phase : Phase) : CPU :=
  let a := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (pixel-256))).store 0xeb 14
  let b := ((a.store 0xce (height phase)).store 0x9f (vertical phase)).store 0x45 1
  let c := ((b.store 0x66e 0x23).store 0x67e 0x52).store 0x67f 0x52
  {((c.store 0x67d 0).store 0x70e 0) with y := 14}

/-- Trace the head and both feet. Match each JSR destination, RTS,
and the tail jump to the horizontal correction. Retain the saved
left tile across the second foot call. -/
def probe (rom : ROM) (pc : Nat) (post : CPU → Bool) (t : CPU) :=
  execute rom (.call 0xe408 0x9be1) (fun u =>
    execute rom (.rtsX 0) (fun v =>
      execute rom (.rtsX 0) post 20 0xe40b v 0 [0])
      16 0x9be1 u 0 []) 22 pc t 0 []

def probeResult (s : CPU) (index dx column row tile : Byte) : CPU :=
  let t := ((s.store 4 index).store 5 ((s.ram 0x86)+dx))
  let u := ((t.store 7 5).store 6 column).store 2 row
  let w := (u.store 3 tile).store 4 (s.ram 0xce &&& 15)
  {w with a := tile, y := index, zero := false, carry := true, negative := false}

def sub (rom : ROM) (pc : Nat) (x : Byte) (post : CPU → Bool) (t : CPU) :=
  execute rom (.rtsX x) post 10 pc t x []

def go (rom : ROM) (pc : Nat) (x : Byte) (site dest : Nat) (post : CPU → Bool) (t : CPU) :=
  execute rom (.call site dest) post 16 pc t x []

def hitHead (rom : ROM) (s : CPU) (post : CPU → Bool) :=
  let head := go rom 0xdf8f 0 0xdf8f 0xdfb0 (fun t =>
    execute rom (.rtsX 0) (sub rom 0xdf92 0 (fun u =>
      execute rom (.before 0xdcf6) post 10 0xdcd8 u 0 [])) 10 0xdfb0 t 0 [])
  go rom 0xdcc1 0 0xdcc1 0xe3e9 (probe rom 0xe3e9
    (go rom 0xdcc4 0 0xdcc6 0xdfa1 (sub rom 0xdfa1 0
      (if s.ram 0x9f < 128 then
        fun u ↦ execute rom (.before 0xdcf6) post 5 0xdcc9 u 0 []
       else go rom 0xdcc9 0 0xdcd5 0xdf8f head)))) s

def leftFoot (rom : ROM) (s : CPU) (post : CPU → Bool) :=
  go rom 0xdcf6 0 0xdcfe 0xe3e8 (probe rom 0xe3e8
    (go rom 0xdd01 0 0xdd01 0xdfa1 (sub rom 0xdfa1 0 post))) s

def rightFoot (rom : ROM) (s : CPU) (post : CPU → Bool) :=
  execute rom (.call 0xdd07 0xe3e8) (probe rom 0xe3e8 post) 4 0xdd04 s 0 []

def finish (rom : ROM) (s : CPU) (saved : Byte) (post : CPU → Bool) :=
  let correct := fun t =>
    execute rom (.before 0xdf4b)
      post
      12 0xdd30 t 1 []
  let floor := go rom 0xdd20 1 0xdd2d 0xdebd (sub rom 0xdebd 1 correct)
  let group := go rom 0xdf9a 0 0xdf9a 0xdfb0 (fun t =>
    execute rom (.rtsX 1) (sub rom 0xdf9d 1 floor) 10 0xdfb0 t 0 [])
  if saved = 0 then
    execute rom (.call 0xdd15 0xdfa1)
      (sub rom 0xdfa1 0 (go rom 0xdd18 0 0xdd1d 0xdf9a group)) 10 0xdd0a s 0 [saved]
  else execute rom (.call 0xdd1d 0xdf9a) group 10 0xdd0a s 0 [saved]

def afterHead (s : CPU) (pixel : Nat) (phase : Phase) :=
  let t := probeResult (embedded s pixel phase) 14 8 222
    (if height phase < 174 then 144 else 160) (if height phase < 174 then 35 else 82)
  if phase.val ≠ 0 then
    { t with y := vertical phase, zero := decide (vertical phase = 0), carry := false }
  else { (t.store 0xff 2).store 0x9f 1 with a := 1, y := 35, carry := false }

def afterLeft (s : CPU) (pixel : Nat) (phase : Phase) :=
  { probeResult (afterHead s pixel phase) 15 3 (if pixel < 477 then 221 else 222)
      160 (if pixel < 477 then 0 else 82) with carry := false, negative := decide (477 ≤ pixel) }

def afterRight (s : CPU) (pixel : Nat) (phase : Phase) :=
  probeResult (afterLeft s pixel phase) 16 12 (if pixel < 484 then 222 else 223) 160 82

def afterFeet (s : CPU) (pixel : Nat) (phase : Phase) :=
  let t := afterRight s pixel phase
  { ((t.store 0 82).store 1 (afterLeft s pixel phase).a).store 0 1 with a := 1, y := height phase &&& 15, carry := true }

def bounce (rom : ROM) (s : CPU) (test : Int → Bool) :=
  hitHead rom s fun h ↦ leftFoot rom h fun l ↦ rightFoot rom l fun r ↦ finish rom r l.a
    (fun u => check rom (fun m => test (velocity m).units) 36 0xdf4b u)

def JumpCode (rom : ROM) :=
  ∀ s pixel phase test, 474 ≤ pixel → pixel ≤ 487 →
    bounce rom (embedded s pixel phase) test =
    check rom (fun m ↦ test (velocity m).units) 36 0xdf4b (s.store 0 1)

theorem result (impede : ImpedeBlock rom) (s : CPU) (pixel : Nat) (phase : Phase) (test : Int → Bool) :
    check rom (fun m ↦ test (velocity m).units) 36 0xdf4b (afterFeet s pixel phase) =
    check rom (fun m ↦ test (velocity m).units) 36 0xdf4b (s.store 0 1) := by
  rw [impede,impede]
  unfold afterFeet afterRight afterLeft afterHead
  by_cases up : phase.val ≠ 0 <;>
    simp [up,velocity,blockSide,push,write,probeResult,embedded,CPU.store]

theorem reset (code : JumpCode rom) (impede : ImpedeBlock rom)
    (s : CPU) (phase : Phase) (low : 474 ≤ pixel) (high : pixel ≤ 487) :
    bounce rom (embedded s pixel phase) (fun v ↦ decide (v ≤ 255)) = true := by
  rw [code s pixel phase _ low high,
    right_wall impede s (fun _ v _ ↦ decide (v ≤ 255))]
  dsimp only
  split <;> apply decide_eq_true <;> omega

/-- If an air update uses this low ceiling, it cannot supply the
positive speed byte needed to break the grounded bound. -/
theorem noEscape (code : JumpCode rom) (impede : ImpedeBlock rom)
    (s : CPU) (phase : Phase) (low : 474 ≤ pixel) (high : pixel ≤ 487)
    (out : bounce rom (embedded s pixel phase) (fun u ↦ decide (u = w)) = true) :
    w ≤ 255 := by
  rw [code s pixel phase _ low high,
    right_wall impede s (fun _ v _ ↦ decide (v = w))] at out
  dsimp only at out
  split at out <;> rw [decide_eq_true_eq] at out <;> omega

open Offsets

/-- After any of the first nine moves the rest of the fifteen
moves cannot cover more than the full recovery allowance. This
works even when an earlier correction moved Mario backwards. -/
theorem remaining (r : Recovery.Trace x b 27 v f) (hi : j ≤ 9) :
    x (b+15) - x (b+j) ≤ 3312 := by
  have w : Window x (b+j) (15-j) (fun i ↦ Recovery.limit (j+i)) := by
    intro i time
    rw [Nat.add_assoc b j i]
    exact recovery_window r (k := 15) (by decide) (by decide) (j+i) (by omega)
  have h := charge w
  rw [show b+j+(15-j) = b+15 by omega] at h
  have all : ∀ q : Fin 10, 640*(15-(q.val : Int)) -
      deficit (fun i ↦ Recovery.limit (q.val+i)) (15-q.val) ≤ 3312 := by decide +kernel
  have bound : 640*(15-(j : Int)) -
      deficit (fun i ↦ Recovery.limit (j+i)) (15-j) ≤ 3312 := all ⟨j,by omega⟩
  unfold lost at h
  omega

/-- Allow unrestricted acceleration after the sixth speed bound. -/
def partialSpeed (i : Nat) : Int :=
  if i ≤ 6 then low i else 1851 + 456*((i : Int)-6)

theorem partialWindow (r : Recovery.Trace x b 27 v f)
    (six : ∀ i ≤ 6, v i ≤ low i) (len : k ≤ 21) :
    Window x b k (fun i ↦ partialSpeed (i+1)) := by
  have speed : ∀ i ≤ 21, v i ≤ partialSpeed i := by
    intro i time
    induction i with
    | zero => exact six 0 (by decide)
    | succ i ih =>
      by_cases small : i+1 ≤ 6
      · simpa [partialSpeed,small] using six (i+1) small
      have := (r.step i (by omega)).gain
      have prev := ih (by omega)
      unfold partialSpeed at prev ⊢
      by_cases edge : i = 6
      · subst i
        change v 6 ≤ 1851 at prev
        change v (6+1) ≤ 2307
        omega
      split at prev <;> split <;> omega
  intro i time
  have := speed (i+1) (by omega)
  have := r.move i (by omega)
  have all : ∀ j : Fin 21, 0 ≤ partialSpeed (j.val+1) ∧
      partialSpeed (j.val+1) < 10496 := by decide +kernel
  have bound : 0 ≤ partialSpeed (i+1) ∧ partialSpeed (i+1) < 10496 := all ⟨i,by omega⟩
  dsimp only
  omega

/-- The opening five calls cannot reach the next head column even
with unrestricted turns. Once these calls satisfy the ground bound,
the 21-move charge rules out more than fifteen drift ticks. -/
theorem column (r : Recovery.Trace x b 27 v f)
    (target : FreezeSearch.Target x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (hi : j ≤ 9) (later : 5 < j → ∀ i ≤ 6, v i ≤ low i) :
    474*256 ≤ x (b+j) ∧ x (b+j) < 488*256 := by
  obtain ⟨hit,pushes,_,duration,_,_,rise,budget,_⟩ := target
  constructor
  · have := remaining r hi
    omega
  by_cases early : j ≤ 5
  · have h := charge (recovery_window r (k := j) (by omega) (by omega))
    have all : ∀ q : Fin 6, 640*(q.val : Int) - deficit Recovery.limit q.val ≤ 512 :=
      by decide +kernel
    have bound : 640*(j : Int) - deficit Recovery.limit j ≤ 512 := all ⟨j,by omega⟩
    unfold lost at h
    omega
  have w := fun k ↦ partialWindow (k := k) r (later (by omega))
  have cost := charge (w (k := 21) (by decide))
  have h := charge (w (k := j) (by omega))
  rw [show deficit (fun i ↦ partialSpeed (i+1)) 21 = 7984 by decide +kernel] at cost
  have all : ∀ q : Fin 10, 640*(q.val : Int) -
      deficit (fun i ↦ partialSpeed (i+1)) q.val ≤ 912 := by decide +kernel
  have bound : 640*(j : Int) -
      deficit (fun i ↦ partialSpeed (i+1)) j ≤ 912 := all ⟨j,by omega⟩
  unfold lost at cost h budget
  omega

/-- Check early air calls until the first one from move four onwards.
From move four onwards even a single reset violates the budget, so
for moves five through nine only fresh launches need checking. -/
def Ceiling (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int) (air : Nat → Bool) :=
  ∀ i < 9, (∀ k < i, 3 ≤ k → air k = false) → air i = true →
    ∃ (s : CPU) (pixel : Nat) (phase : Phase),
      (256 ≤ v (i+1) → (pixel : Int) = x (b+i+1)/256) ∧
      bounce rom (embedded s pixel phase)
        (fun u ↦ decide (u = v (i+1))) = true

/-- A surviving positive speed links the probe to the movement
position. No probe position bound or release position is assumed. -/
theorem underCeiling (code : MotionCode rom) (impede : ImpedeBlock rom)
    (jump : JumpCode rom) (seq : Sequence rom x b v f air)
    (target : FreezeSearch.Target x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (ceiling : Ceiling rom x b v air) :
    FreezeSearch.Protected x b := by
  have trace := seq.trace code impede
  refine protectedRelease code impede seq ?_ ?_
  · intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      cases e : air i with
      | false => exact .inl rfl
      | true =>
        right
        by_cases pos : 256 ≤ v (i+1)
        · have prior : ∀ k < i, 3 ≤ k → air k = false := by
            intro k earlier late
            have short : Recovery.Trace x b 21 v f :=
              ⟨trace.start,fun j hj ↦ trace.step j (by omega),fun j hj ↦ trace.move j (by omega)⟩
            have fast := noReset target short (j := k+1) (by omega) (by omega)
            exact (ih k earlier (by omega)).resolve_right (by omega)
          obtain ⟨s,p,phase,link,out⟩ := ceiling i hi prior e
          have eq := link pos
          have bounds := column trace target left right (j := i+1) (by omega) (by
            intro late j hj
            have data := fun k hk ↦ (Call.bounds code (seq.calls k hk)).2.2
            have start := seq.start impede
            have first := (data 0 (by decide)).1 (ih 0 (by omega) (by decide)) rfl start.1 start.2
            exact (prefixSpeed trace first (n := 5)
              (fun k hk ↦ (data k (by omega)).2 (ih k (by omega) (by omega)))
              (by decide) hj).1)
          rw [← Nat.add_assoc] at bounds
          exact noEscape jump impede s phase (by omega) (by omega) out
        · omega
  · obtain ⟨_,pushes,_,duration,_⟩ := target
    omega

/-- Sufficient local conditions for the 4-2 split. Only a contact
that meets the earlier frame rule's numerical requirements needs
a movement sequence and a ceiling certificate. -/
theorem ceilingSplit (code : MotionCode rom) (impede : ImpedeBlock rom)
    (jump : JumpCode rom) (path : FourTwo.Search ticks count x)
    (card : Card 19 4 (542 + ticks + 48 + 27 + 48) elapsed)
    (cover : count = 1 → ∀ a b, 50 ≤ a → b+21+6+475 ≤ ticks →
      FreezeSearch.Target x a b →
      466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
      ∃ v f air, Sequence rom x b v f air ∧
        Ceiling rom x b v air) :
    1891 ≤ elapsed := by
  refine FourTwo.split (.inr (.inl ⟨count,x,path,?_⟩)) card
  intro one a b start finish target
  obtain ⟨left,right,v,f,air,seq,ceiling⟩ := cover one a b start finish target
  exact underCeiling code impede jump seq target left right ceiling

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ceilingSplit
#print axioms Speedrun.Warps.Skid.underCeiling
#print axioms Speedrun.Warps.Skid.reset
