import Speedrun.SecondContact
import Speedrun.WallMask
import Speedrun.HotFlight
import Speedrun.FallingBand
import Speedrun.DriftForce
import Speedrun.ImpedeKeep
import Speedrun.SkidProbe
import Speedrun.SkidScroll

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

/-- In each of the four rows, offsets five through fifteen
take the horizontal correction branch instead of landing. -/
def FootBand (y : Nat) := 117 ≤ y ∧ y ≤ 175 ∧ 5 ≤ y % 16

def leftCell (y : Nat) := 0x64d + 16*((y-112)/16)

/-- Start after head processing, including a possible block-object
call. No head tile, incoming registers or speed bytes are fixed. -/
def footSetup (s : CPU) (pixel y : Nat) : CPU :=
  let a := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (pixel-256))).store 0xeb 14
  let b := (a.store 0xce (BitVec.ofNat 8 y)).store 0x45 1
  let c := if pixel < 477 then b.store (leftCell y) 0 else b
  ((c.store (leftCell y + 1) 0x52).store (leftCell y + 2) 0x52).store 0x70e 0

def feet (rom : ROM) (t : CPU) (test : Byte → Bool) :=
  leftFoot rom t fun l ↦ rightFoot rom l fun r ↦ finish rom r l.a (fun u ↦ test (u.ram 0))

def FeetCode (rom : ROM) :=
  ∀ s pixel y test, 474 ≤ pixel → pixel ≤ 487 → FootBand y →
    feet rom (footSetup s pixel y) test = choose (s.ram 0x9f).msb false (test 1)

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

def contact (rom : ROM) (s : CPU) (test : CPU → Bool) :=
  hitHead rom s fun h ↦ leftFoot rom h fun l ↦ rightFoot rom l fun r ↦ finish rom r l.a test

def bounce (rom : ROM) (s : CPU) (test : Int → Bool) :=
  contact rom s (fun u => check rom (fun m => test (velocity m).units) 36 0xdf4b u)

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

open NES

/-- The small-player probe and tile assumptions. Horizontal position,
velocity, facing and movement direction are all unconstrained. -/
structure Layout (t : CPU) (phase : Phase) : Prop where
  index : t.y = 14
  saved : t.ram 0xeb = 14
  y : t.ram 0xce = height phase
  vy : t.ram 0x9f = vertical phase
  head : t.ram 0x66e = 0x23
  empty : t.ram 0x67d = 0
  floor : t.ram 0x67e = 0x52
  next : t.ram 0x67f = 0x52
  spring : t.ram 0x70e = 0

/-- Link the direction update to the probe through the scroll and
sprite routines. Trace the probe instructions and their memory
writes up to the wall handler. No wall side is specified. -/
def AirContact (rom : ROM) (x v : Int) :=
  ∃ (s t u : CPU) (phase : Phase) (m : RAM), Layout t phase ∧
    (∀ test, run rom (.call 0xb14c 0xaf93) test 7 0xb141 s = test m) ∧
    Scroll.Trace rom 0xb14c m t.ram ∧
    (∀ test, contact rom t test = test u) ∧
    Background.ProbeTrace rom t.ram u.ram ∧
    ∀ test : Int → Int → Bool,
      check rom (fun m ↦ test (coord m) (velocity m).units) 36 0xdf4b u = test x v

theorem positiveDirection (direction : DirectionBlock rom) (s t : CPU)
    (update : run rom (.call 0xb14c 0xaf93) (fun m ↦ decide
      (m 0x45 = t.ram 0x45 ∧ (m 0x57 = t.ram 0x57 ∨ t.ram 0x57 = 0))) 7 0xb141 s = true)
    (positive : 256 ≤ (velocity t.ram).units) : t.ram 0x45 = 1 := by
  have speed : 0 < (t.ram 0x57).toNat ∧ (t.ram 0x57).toNat < 128 := by
    simp only [velocity,Velocity.units,signedByte,BitVec.val_toFin] at positive
    by_cases h : (t.ram 0x57).toNat < 128 <;> simp only [h,↓reduceIte] at positive <;> omega
  rw [direction] at update
  have sign (b : Byte) : inv b.msb = true ↔ b.toNat < 128 := by
    revert b
    decide +kernel
  have zero (b : Byte) : equal b 0 = true ↔ b.toNat = 0 := by
    revert b
    decide +kernel
  simp only [write,choose,zero,sign,
    show 0x57 ≠ (0x45 : Nat) by decide, ↓reduceIte] at update
  repeat' split at update
  all_goals rw [decide_eq_true_eq] at update
  all_goals obtain ⟨dir,eq|cleared⟩ := update
  all_goals try rw [cleared] at speed; contradiction
  all_goals first | exact dir.symm | rw [← eq] at speed; omega

theorem sameStore (s : CPU) (addr : Nat) (b : Byte) (eq : s.ram addr = b) :
    s.store addr b = s := by
  subst b
  have id : (fun i ↦ if i = addr then s.ram addr else s.ram i) = s.ram := by
    funext i
    split <;> simp_all
  unfold CPU.store
  rw [id]

theorem Layout.matchProbe (layout : Layout t phase) (right : t.ram 0x45 = 1)
    (lo : 474*256 ≤ coord t.ram) (hi : coord t.ram < 488*256) :
    ∃ pixel, 474 ≤ pixel ∧ pixel ≤ 487 ∧ embedded t pixel phase = t := by
  simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin] at lo hi
  have page : t.ram 0x6d = 1 := by
    rw [← BitVec.toNat_inj]
    change _ = 1
    omega
  refine ⟨256 + (t.ram 0x86).toNat,by omega,by omega,?_⟩
  have pixel : t.ram 0x86 = BitVec.ofNat 8 (256 + (t.ram 0x86).toNat - 256) := by
    simp
  simp only [embedded,sameStore t _ _ page,sameStore t _ _ pixel,
    sameStore t _ _ layout.saved,sameStore t _ _ layout.y,sameStore t _ _ layout.vy,
    sameStore t _ _ right,sameStore t _ _ layout.head,sameStore t _ _ layout.floor,
    sameStore t _ _ layout.next,sameStore t _ _ layout.empty,sameStore t _ _ layout.spring]
  rw [← layout.index]

theorem AirContact.slow (direction : DirectionBlock rom) (jump : JumpCode rom)
    (stores : Background.ProbeCode rom) (scroll : Scroll.Code rom)
    (impede : ImpedeBlock rom) (air : AirContact rom x v)
    (lo : 474*256 ≤ x) (hi : x < 488*256) : v ≤ 255 := by
  apply Int.le_of_not_gt
  intro fast
  obtain ⟨s,t,u,phase,m,layout,update,between,path,writes,exit⟩ := air
  obtain ⟨same,vel⟩ := writes.keep stores (.inl rfl)
  have out := exit (fun p w ↦ decide (p = x ∧ w = v))
  obtain ⟨atX,atV⟩ := retained impede u (x := x) (v := v) (by omega)
    (out.trans (decide_eq_true ⟨rfl,rfl⟩))
  have right := positiveDirection direction s t (by
    rw [update]
    exact decide_eq_true (Scroll.stable scroll between)) (by rw [vel,atV]; omega)
  obtain ⟨pixel,low,high,eq⟩ := layout.matchProbe right (by omega) (by omega)
  have hit : bounce rom (embedded t pixel phase) (fun w ↦ decide (w = v)) = true := by
    rw [eq]
    unfold bounce
    rw [path,exit (fun _ w ↦ decide (w = v))]
    simp
  have := noEscape jump impede t phase low high hit
  omega

/-- At $DCF6 only the saved small-player index, foot tiles,
spring and vertical state matter. The head tile is unrestricted. -/
structure FootTiles (t : CPU) : Prop where
  saved : t.ram 0xeb = 14
  empty : 256 + (t.ram 0x86).toNat < 477 → t.ram (leftCell (t.ram 0xce).toNat) = 0
  floor : t.ram (leftCell (t.ram 0xce).toNat + 1) = 0x52
  next : t.ram (leftCell (t.ram 0xce).toNat + 2) = 0x52
  spring : t.ram 0x70e = 0

structure FootLayout (rom : ROM) (t : CPU) : Prop extends FootTiles t where
  band : FootBand (t.ram 0xce).toNat
  down : (t.ram 0x9f).msb = false ∨ Background.BumpTrace rom t.ram

/-- The head routine may call the block-object handler. Trace
its stores before starting the precise foot simulation. -/
def FootRun (rom : ROM) (x v : Int) (t : CPU) :=
  ∃ (s u : CPU) (m n : RAM),
    (∀ test, run rom (.call 0xb14c 0xaf93) test 7 0xb141 s = test m) ∧
    Scroll.Trace rom 0xb14c m n ∧ Background.HeadTrace rom n t.ram ∧
    (∀ test, feet rom t test = test (u.ram 0)) ∧
    Background.ProbeTrace rom t.ram u.ram 0xdcf6 ∧
    ∀ test : Int → Int → Bool,
      check rom (fun m ↦ test (coord m) (velocity m).units) 36 0xdf4b u = test x v

def FeetContact (rom : ROM) (x v : Int) :=
  ∃ t : CPU, FootLayout rom t ∧ FootRun rom x v t

def FeetAt (rom : ROM) (pixel : Nat) :=
  ∀ s y test, FootBand y →
    feet rom (footSetup s pixel y) test = choose (s.ram 0x9f).msb false (test 1)

theorem FeetContact.slowAt (direction : DirectionBlock rom) (code : FeetAt rom (x/256).toNat)
    (stores : Background.ProbeCode rom) (scroll : Scroll.Code rom)
    (blocks : Background.HeadCode rom) (bump : Background.BumpCode rom)
    (impede : ImpedeBlock rom) (air : FeetContact rom x v)
    (lo : 256*256 ≤ x) (hi : x < 512*256) : v ≤ 255 := by
  apply Int.le_of_not_gt
  intro fast
  obtain ⟨t,layout,s,u,m,n,update,between,head,path,writes,exit⟩ := air
  obtain ⟨same,vel⟩ := writes.keep stores (.inr rfl)
  have out := exit (fun p w ↦ decide (p = x ∧ w = v))
  obtain ⟨atX,atV⟩ := retained impede u (x := x) (v := v) (by omega)
    (out.trans (decide_eq_true ⟨rfl,rfl⟩))
  have right := positiveDirection direction s t (by
    rw [update]
    apply decide_eq_true
    obtain ⟨dir,speed⟩ := head.keep stores blocks
    rw [← dir,← speed]
    exact Scroll.stable scroll between) (by rw [vel,atV]; omega)
  have bounds : 256*256 ≤ coord t.ram ∧ coord t.ram < 512*256 := by omega
  simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin] at bounds
  have page : t.ram 0x6d = 1 := by
    rw [← BitVec.toNat_inj]
    change _ = 1
    omega
  let p := 256 + (t.ram 0x86).toNat
  have pixel : t.ram 0x86 = BitVec.ofNat 8 (p - 256) := by simp [p]
  have y : t.ram 0xce = BitVec.ofNat 8 (t.ram 0xce).toNat := by simp
  have setup : footSetup t p (t.ram 0xce).toNat = t := by
    have empty : (if p < 477 then t.store (leftCell (t.ram 0xce).toNat) 0 else t) = t := by
      split
      · exact sameStore t _ _ (layout.empty (by assumption))
      · rfl
    simp only [footSetup,sameStore t _ _ page,sameStore t _ _ pixel,
      sameStore t _ _ layout.saved,sameStore t _ _ y,sameStore t _ _ right,
      empty,sameStore t _ _ layout.floor,sameStore t _ _ layout.next,sameStore t _ _ layout.spring]
  have pixelEq : (x/256).toNat = p := by
    simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin] at same atX
    unfold p
    omega
  rw [pixelEq] at code
  have side := code t _ (fun a ↦ decide (a = 1)) layout.band
  have down : (t.ram 0x9f).msb = false := by
    rcases layout.down with down | hit
    · exact down
    · rcases hit.stopped bump blocks.1 with stop | stopped
      · rw [stop]
        rfl
      · have pos : 256 ≤ (velocity t.ram).units := by rw [vel,atV]; omega
        simp [velocity,Velocity.units,signedByte,stopped] at pos
        omega
  rw [setup,path,down] at side
  simp [choose] at side
  have result := right_wall impede u (fun _ w _ ↦ decide (w = v))
  erw [sameStore u _ _ side,exit (fun _ w ↦ decide (w = v))] at result
  dsimp only at result
  split at result <;> simp at result <;> omega

theorem FeetContact.slow (direction : DirectionBlock rom) (code : FeetCode rom)
    (stores : Background.ProbeCode rom) (scroll : Scroll.Code rom)
    (blocks : Background.HeadCode rom) (bump : Background.BumpCode rom)
    (impede : ImpedeBlock rom) (air : FeetContact rom x v)
    (lo : 474*256 ≤ x) (hi : x < 488*256) : v ≤ 255 := by
  exact air.slowAt direction (fun s y test ↦ code s _ y test (by omega) (by omega))
    stores scroll blocks bump impede (by omega) (by omega)

open Offsets

/-- After any of the first ten moves the rest of the fifteen
moves cannot cover more than the full recovery allowance. This
works even when an earlier correction moved Mario backwards. -/
theorem remaining (r : Recovery.Trace x b 21 v f) (hi : j ≤ 10) :
    x (b+15) - x (b+j) ≤ 3312 := by
  have w : Window x (b+j) (15-j) (fun i ↦ Recovery.limit (j+i)) := by
    intro i time
    rw [Nat.add_assoc b j i]
    exact recovery_window r (k := 15) (by decide) (by decide) (j+i) (by omega)
  have h := charge w
  rw [show b+j+(15-j) = b+15 by omega] at h
  have all : ∀ q : Fin 11, 640*(15-(q.val : Int)) -
      deficit (fun i ↦ Recovery.limit (q.val+i)) (15-q.val) ≤ 3312 := by decide +kernel
  have bound : 640*(15-(j : Int)) -
      deficit (fun i ↦ Recovery.limit (j+i)) (15-j) ≤ 3312 := all ⟨j,by omega⟩
  unfold lost at h
  omega

/-- Allow unrestricted acceleration after the sixth speed bound. -/
def partialSpeed (i : Nat) : Int :=
  if i ≤ 6 then low i else 1851 + 456*((i : Int)-6)

theorem partialWindow (r : Recovery.Trace x b 21 v f)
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
theorem column (r : Recovery.Trace x b 21 v f)
    (target : FreezeSearch.Target x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (hi : j ≤ 9) (later : 5 < j → ∀ i ≤ 6, v i ≤ low i) :
    474*256 ≤ x (b+j) ∧ x (b+j) < 488*256 := by
  obtain ⟨hit,pushes,_,duration,_,_,rise,budget,_⟩ := target
  constructor
  · have := remaining r (j := j) (by omega)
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

/-- After move skip even one reset exceeds the budget. Only the
first airborne call after that point needs a collision trace. -/
def Contacts (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int)
    (air : Nat → Bool) (skip len : Nat) :=
  ∀ i < len, (∀ k < i, skip ≤ k → air k = false) → air i = true →
    AirContact rom (x (b+i+1)) (v (i+1))

def Ceiling (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int) (air : Nat → Bool) :=
  Contacts rom x b v air 3 9

/-- Direction and pixel are derived from the call trace and budget. -/
theorem grounded (code : MotionCode rom) (impede : ImpedeBlock rom)
    (direction : DirectionBlock rom) (jump : JumpCode rom) (stores : Background.ProbeCode rom)
    (scroll : Scroll.Code rom) (trace : Recovery.Trace x b 21 v f)
    (start : 0 ≤ v 0) (calls : Calls rom x b v f air len) (size : len ≤ 9)
    (target : FreezeSearch.Target x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (positive : ∀ k, skip ≤ k → k < len → 256 ≤ v (k+1))
    (ceiling : Contacts rom x b v air skip len) :
    ∀ i < len, air i = false ∨ v (i+1) ≤ 255 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    cases e : air i with
    | false => exact .inl rfl
    | true =>
      right
      by_cases pos : 256 ≤ v (i+1)
      · have prior : ∀ k < i, skip ≤ k → air k = false := by
          intro k earlier late
          have fast := positive k late (by omega)
          exact (ih k earlier (by omega)).resolve_right (by omega)
        have airCall := ceiling i hi prior e
        have bounds := column trace target left right (j := i+1) (by omega) (by
          intro late j hj
          have data := fun k hk ↦ (Call.bounds code (calls k hk)).2.2
          have first := (data 0 (by omega)).1 (ih 0 (by omega) (by omega)) rfl start trace.start
          exact (prefixSpeed trace (by decide) first (n := 5)
            (fun k hk ↦ (data k (by omega)).2 (ih k (by omega) (by omega)))
            (by decide) hj).1)
        rw [← Nat.add_assoc] at bounds
        exact airCall.slow direction jump stores scroll impede bounds.1 bounds.2
      · omega

theorem underCeiling (code : MotionCode rom) (impede : ImpedeBlock rom)
    (direction : DirectionBlock rom) (jump : JumpCode rom) (stores : Background.ProbeCode rom)
    (scroll : Scroll.Code rom) (seq : Sequence rom x b v f air)
    (target : FreezeSearch.Target x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (ceiling : Ceiling rom x b v air) :
    FreezeSearch.Protected x b := by
  have trace := seq.trace code impede
  have short : Recovery.Trace x b 21 v f :=
    ⟨trace.start,fun j hj ↦ trace.step j (by omega),fun j hj ↦ trace.move j (by omega)⟩
  refine protectedRelease code impede seq ?_ ?_
  · exact grounded code impede direction jump stores scroll short (seq.start impede).1
      (fun k hk ↦ seq.calls k (by omega)) (by decide) target left right
      (fun k lo hi ↦ noReset target short (by omega) (by omega)) ceiling
  · obtain ⟨_,pushes,_,duration,_⟩ := target
    omega

/-- Once facing right at a positive speed within the prefix bound,
a contender cannot turn away before move nine. Air calls are unrestricted. -/
theorem rightPrefix (code : MotionCode rom) (trace : Recovery.Trace x b 21 v f)
    (calls : Calls rom x b v f air 8)
    (positive : ∀ i, 3 ≤ i → i ≤ 9 → 256 ≤ v i)
    (start : 2 ≤ j) (prefixBound : ∀ k ≤ j, v k ≤ prefixLimit k)
    (moving : 256 ≤ v j) (face : f j = 1) :
    ∀ k ≤ 9, v k ≤ prefixLimit k := by
  suffices h : ∀ k ≤ 9, v k ≤ prefixLimit k ∧ (j ≤ k → k ≤ 8 → f k = 1) from
    fun k hk ↦ (h k hk).1
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨prefixBound 0 (by omega),by omega⟩
  | succ k ih =>
    intro hk
    by_cases early : k+1 ≤ j
    · refine ⟨prefixBound _ early,?_⟩
      intro late _
      rwa [show k+1 = j by omega]
    obtain ⟨bound,dir⟩ := ih (by omega)
    have right := dir (by omega) (by omega)
    have pos : 256 ≤ v k := by
      by_cases eq : k = j
      · rwa [eq]
      · exact positive k (by omega) (by omega)
    have small : v k < 2816 := by
      unfold prefixLimit at bound
      repeat' split at bound
      all_goals omega
    have gain := (trace.step k (by omega)).right pos (by omega) right
    constructor
    · unfold prefixLimit at bound ⊢
      repeat' split at bound
      all_goals repeat' split
      all_goals omega
    · intro _ h
      apply Classical.byContradiction
      intro away
      have := (Call.details code (calls k h)).1 pos small right away
      have := positive (k+1) (by omega) hk
      omega

/-- The only airborne moves that need a collision check. The first
must exceed 483 facing away from Right. Later moves must exceed 711
while continuing to face away from Right. -/
def FastAir (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) (i : Nat) :=
  air i = true ∧ ((i = 0 ∧ 483 < v 1 ∧ f 1 ≠ 1) ∨
    (0 < i ∧ 256 ≤ v i ∧ v i ≤ 711 ∧ f i ≠ 1 ∧ f (i+1) ≠ 1 ∧ 711 < v (i+1)))

theorem fastAir (code : MotionCode rom) (trace : Recovery.Trace x b 21 v f)
    (calls : Calls rom x b v f air 8) (start : 0 ≤ v 0)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s) :
    ∃ i < 4, FastAir v f air i := by
  apply Classical.byContradiction
  intro none
  have cap : v 1 ≤ max (v 0) 0 + 456 := (trace.step 0 (by decide)).gain
  have initial := trace.start
  have first : f 1 ≠ 1 → v 1 ≤ 483 := by
    intro away
    cases e : air 0 with
    | false =>
      have : v 1 ≤ 456 := (Call.bounds code (calls 0 (by decide))).2.2.1
        (.inl e) rfl start initial
      omega
    | true =>
      exact Int.le_of_not_gt fun h ↦ none ⟨0,by decide,e,.inl ⟨rfl,h,away⟩⟩
  have bounds : ∀ i ≤ 4, v i ≤ prefixLimit i ∧ (f i ≠ 1 → v i ≤ 711) := by
    intro i
    induction i with
    | zero =>
      have := trace.start
      simp [prefixLimit]
      omega
    | succ i ih =>
      intro time
      by_cases zero : i = 0
      · subst i
        simp [prefixLimit]
        omega
      obtain ⟨upper,away⟩ := ih (by omega)
      have gain := (trace.step i (by omega)).gain
      have right := (trace.step i (by omega)).right
      have small : v i < 2816 := by
        unfold prefixLimit at upper
        repeat' split at upper
        all_goals omega
      have awayBound : f i ≠ 1 → v i ≤ 483 + 228*((i : Int)-1) := by
        by_cases one : i = 1
        · subst i
          omega
        omega
      constructor
      · unfold prefixLimit at upper ⊢
        repeat' split at upper
        all_goals repeat' split
        all_goals omega
      · intro next
        apply Int.le_of_not_gt
        intro high
        have pos : 256 ≤ v i := by omega
        have data := Call.details code (calls i (by omega))
        have back : f i ≠ 1 := by
          intro face
          have := data.1 pos small face next
          omega
        cases e : air i with
        | false =>
          have := data.2.2.2.2 (.inl e) pos small next
          omega
        | true =>
          exact none ⟨i,time,e,.inr ⟨by omega,pos,away back,back,next,high⟩⟩
  have budget := candidate.budget opening
  have positive := (shortlist candidate opening).2.2 v f trace
  by_cases face : f 4 = 1
  · have := eightPrice trace candidate.1 (rightPrefix code trace calls positive
      (j := 4) (by decide) (fun i hi ↦ (bounds i hi).1) (positive 4 (by decide) (by decide)) face)
    omega
  · have third : v 3 ≤ 711 := by
      apply (bounds 3 (by decide)).2
      intro right
      have bound : v 3 ≤ 1167 := (bounds 3 (by decide)).1
      have : v 4 ≤ 255 := (Call.details code (calls 3 (by decide))).1
        (positive 3 (by decide) (by decide)) (by omega) right face
      have := positive 4 (by decide) (by decide)
      omega
    have := fourPrice trace candidate.1 (fun i hi ↦ (bounds i (by omega)).1) third
      ((bounds 4 (by decide)).2 face)
    omega

theorem necessaryAir (code : MotionCode rom) (trace : Recovery.Trace x b 21 v f)
    (calls : Calls rom x b v f air 8) (start : 0 ≤ v 0)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s) :
    ∃ i < 4, FastAir v f air i ∧
      (1024 ≤ slip x a b → i = 0 ∧ 512 ≤ v 1 ∧ f 1 ≠ 1) := by
  by_cases drift : 1024 ≤ slip x a b
  · have gain : v 1 ≤ max (v 0) 0 + 456 := (trace.step 0 (by decide)).gain
    have cap := trace.start
    have turn := (Call.details code (calls 1 (by decide))).1
    have fast := immediate trace (fun _ ↦ turn (by omega) (by omega)) candidate opening drift
    refine ⟨0,by decide,⟨?_,.inl ⟨rfl,by omega,fast.2⟩⟩,fun _ ↦ ⟨rfl,fast⟩⟩
    cases e : air 0 with
    | true => rfl
    | false =>
      have : v 1 ≤ 456 := (Call.bounds code (calls 0 (by decide))).2.2.1 (.inl e) rfl start cap
      omega
  · obtain ⟨i,hi,escape⟩ := fastAir code trace calls start candidate opening
    exact ⟨i,hi,escape,fun h ↦ False.elim (drift h)⟩

/-- A four-pixel shortfall needs neither the eight movement calls
nor collision coverage to discard a slow or matched release. -/
theorem fastRelease (code : MotionCode rom) (select : Selector.Selector rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (trace : Recovery.Trace x b 21 v f) (late : 1024 ≤ slip x a b) :
    512 ≤ v 1 ∧ ¬ Matched rom (v 1) := by
  have speed : 512 ≤ v 1 := by
    apply Int.le_of_not_gt
    intro slow
    have := (immediate trace (by omega) candidate opening late).1
    omega
  exact ⟨speed,fun matched ↦ by have := matched.slow code select; omega⟩

/-- For impacts at pixels 466 through 468, the camera and drift
bounds place the first eight recovery moves inside the probe interval.
On later moves the position can instead be checked directly. -/
def InWall (x : Nat → Int) (a b j : Nat) :=
  (j ≤ 8 ∧ 466*256 ≤ x (a+1) ∧ x (a+1) < 469*256) ∨
    (474*256 ≤ x (b+j) ∧ x (b+j) < 488*256)

theorem noWallContact (code : MotionCode rom) (impede : ImpedeBlock rom)
    (direction : DirectionBlock rom) (jump : JumpCode rom) (stores : Background.ProbeCode rom)
    (scroll : Scroll.Code rom) (foot : FeetCode rom) (blocks : Background.HeadCode rom)
    (bump : Background.BumpCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+26 ≤ n-6) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (seq : Sequence rom x b v f air)
    (lo : 2 ≤ j) (hi : j ≤ 14) (place : InWall x a b j)
    (second : j = 2 → FirstWall rom x b v f air ∨ SecondContact rom x b v) :
    ¬ (AirContact rom (x (b+j)) (v j) ∨ FeetContact rom (x (b+j)) (v j)) := by
  have r := seq.trace code impede
  have trace : Recovery.Trace x b 21 v f :=
    ⟨r.start,fun i hi ↦ r.step i (by omega),fun i hi ↦ r.move i (by omega)⟩
  have positive : 256 ≤ v j := by
    by_cases early : j = 2
    · subst j
      rcases second rfl with hit | hit
      · exact (firstWall code impede room short endpt candidate opening seq hit).1
      exact secondContact code impede room short endpt candidate opening seq hit
    exact noResetFrom candidate.1 trace (by omega) hi (fun _ ↦ candidate.budget opening)
  have bounds : 474*256 ≤ x (b+j) ∧ x (b+j) < 488*256 := by
    rcases place with ⟨time,left,right⟩ | direct
    · have := (shortlist candidate opening).1
      have := remaining trace (j := j) (by omega)
      have := firstEight trace time
      obtain ⟨_,pushes,_,_,_,_,rise,_⟩ := candidate.1
      omega
    exact direct
  intro contact
  have : v j ≤ 255 := contact.elim
    (fun h ↦ h.slow direction jump stores scroll impede bounds.1 bounds.2)
    (fun h ↦ h.slow direction foot stores scroll blocks bump impede bounds.1 bounds.2)
  omega

/-- The exact opening needs only eight movement calls and a 21-move
recovery trace. No extra room between recovery and braking is needed.
This is a direct certificate for the global route proof. -/
theorem openingRooms (code : MotionCode rom) (impede : ImpedeBlock rom)
    (direction : DirectionBlock rom) (jump : JumpCode rom) (stores : Background.ProbeCode rom)
    (scroll : Scroll.Code rom) (foot : FeetCode rom) (blocks : Background.HeadCode rom)
    (bump : Background.BumpCode rom) (index : Index.Code rom bg hs pcs)
    (select : Selector.Selector rom) (animation : Animation rom) (path : FourTwo.Search ticks count x)
    (opening : Drop.Opening x s)
    (cover : count = 1 → ∀ a b, 50 ≤ a → b+21+6+475 ≤ ticks →
      FreezeSearch.Target x a b → b-a-1 ≤ 15 →
      Schedule x a b →
      (∀ y w row g, FallingBand x y w a b row g → 96 ≤ g →
        (∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1))) →
        g < 135 ∧ x b - x (a+1) ≤ 2304 ∧ (101 ≤ g → x b - x (a+1) ≤ 2048) ∧
        ∃ i, a+1 ≤ i ∧ i+7 < b ∧ x i < x (i+1) ∧ 0 ≤ w i ∧ w i ≤ 114) →
      ∀ n, n ≤ 576 → FreezeSearch.Room x n count →
        (∀ v f air, (b ≤ 523 ∨ x (b+2) ≤ 1273*256) → Sequence rom x b v f air →
          (FirstWall rom x b v f air → 256 ≤ v 2 ∧
            ((b = a+11 ∧ slip x a b ≤ 111) ∨ (b = a+12 ∧ slip x a b ≤ 367) ∨
             (b = a+13 ∧ slip x a b ≤ 192))) ∧
          (∀ ps, MaskSpan.Audit ps → ¬ LinkedWall rom ps x b v f air) ∧
          ¬ SecondWall rom x b v f air ∧
          (∀ j, 2 ≤ j → j ≤ 14 → InWall x a b j →
            (j = 2 → FirstWall rom x b v f air ∨ SecondContact rom x b v) →
            ¬ (AirContact rom (x (b+j)) (v j) ∨ FeetContact rom (x (b+j)) (v j))) ∧
          (v 2 ≤ 255 → b = a+12 ∧ slip x a b ≤ 192 ∧ 512 ≤ v 3 ∧ f 3 ≠ 1 ∧
            AfterReset v f air)) →
        (∀ v f air, (b ≤ 525 ∨ x b ≤ 1273*256) →
          Recovery.Trace x b 24 v f → TailCalls rom x b v f air → BrakeEvidence rom x n →
          b-a-1 ≤ 14 ∧ slip x a b ≤ 1040 ∧
          (1024 ≤ slip x a b → FourSlip x a b ∧ HighRecovery rom v f air)) →
        (∀ v f air, b ≤ 216 → Recovery.Trace x b 24 v f → TailCalls rom x b v f air →
          lost x b ≤ 14096 ∧ (BrakeEvidence rom x n → lost x b ≤ 14080)) →
        (∀ v f air, 466*256 ≤ x (a+1) → x (a+1) < 469*256 →
          Recovery.Trace x b 24 v f → TailCalls rom x b v f air →
          BrakeEvidence rom x n → slip x a b < 1024) →
      (∀ v f air, Recovery.Trace x b 21 v f → CrossingCalls rom x b v f air →
        14080 < lost x b → GroundCrossing v f air) →
      (∀ v f air, Recovery.Trace x b 21 v f → CapCalls rom x b v f air → lost x b ≤ 14400) →
      (∀ v f, Recovery.Trace x b 21 v f → 1024 ≤ slip x a b →
        512 ≤ v 1 ∧ ¬ Matched rom (v 1)) →
      (∀ j < b, DriftCall rom (x j) (x (j+1)) → lost x j ≤ 14096) →
      ∃ v f air, Recovery.Trace x b 21 v f ∧ Calls rom x b v f air 8 ∧
        ((∃ j, 2 ≤ j ∧ j ≤ 8 ∧ (∀ k ≤ j, v k ≤ prefixLimit k) ∧ 256 ≤ v j ∧ f j = 1) ∨
         (0 ≤ v 0 ∧ ((466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧ Contacts rom x b v air 2 4) ∨
          (∀ i < 4, FastAir v f air i →
            (1024 ≤ slip x a b → i = 0 ∧ 512 ≤ v 1 ∧ f 1 ≠ 1) →
            (Urgent x a b → FlightFive v f air ∧ FlightPath x b v f) →
            (∀ hot, Urgent x a b → LinkedCalls rom v f hot →
              FlightSeven v f air ∧ hot 5 = true ∧ hot 6 = true) →
            (∀ hot, Urgent x a b → HotCalls rom v f hot → HotFlight v hot) →
            (a = 199 → b = 213 → x b ≤ 121872 →
              696 ≤ v 1 ∧ 240 ≤ v 0 ∧ ImpactRestriction rom (v 0) (v 1) ∧
              (∀ saved, AirSelection rom saved (v 1) → 25 ≤ saved)) →
            (i = 0 ∧ Matched rom (v 1)) ∨
            466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
            (∃ j < 8, (j = i ∨ 2 ≤ j ∨ Urgent x a b) ∧
              (AirContact rom (x (b+j+1)) (v (j+1)) ∨
               FeetContact rom (x (b+j+1)) (v (j+1))))))))) :
    FourTwo.Rooms ticks := by
  by_cases slowRoom : 1052 ≤ ticks
  · exact FourTwo.attainable slowRoom
  refine .inr (.inl ⟨count,x,path,?_⟩)
  intro one a b start finish candidate
  obtain ⟨duration,_,fast⟩ := shortlist candidate opening
  obtain ⟨n,m,y,u,t,room,roof,time⟩ := path
  have := Roof.lower roof
  have short : n ≤ 576 := by omega
  have anywhere (v f air) (early : b ≤ 525 ∨ x b ≤ 1273*256)
      (r : Recovery.Trace x b 24 v f) (calls : TailCalls rom x b v f air)
      (brake : BrakeEvidence rom x n) :
      b-a-1 ≤ 14 ∧ slip x a b ≤ 1040 ∧
      (1024 ≤ slip x a b → FourSlip x a b ∧ HighRecovery rom v f air) := by
    have endpt := roomForTail room opening (by omega) early
    have := (budget24 code room short endpt).2 brake
    have := (tailPrice code r calls).1
    obtain ⟨_,length,loss,_⟩ := wallSchedule candidate opening (by omega)
    exact ⟨length,loss,fourSlipForce code impede select room short endpt candidate opening r calls brake⟩
  obtain ⟨v,f,air,trace,calls,covering⟩ :=
    cover one a b start finish candidate.1 duration (schedule candidate opening)
      (fun _ _ _ _ ↦ fallingContender code index candidate) n short room
      (fun _ _ _ early seq ↦ by
        have endpt : b+26 ≤ n-6 :=
          roomForTail room opening (b := b+2) (by omega) (by omega)
        refine ⟨firstWall code impede room short endpt candidate opening seq,
          fun _ audit ↦ noLinkedWall code impede audit room short endpt candidate opening seq,
          noSecondWall code impede room short endpt candidate opening seq,
          fun _ ↦ noWallContact code impede direction jump stores scroll foot blocks bump
            room short endpt candidate opening seq,?_⟩
        intro reset
        obtain ⟨clock,loss,_,_,_,fast⟩ :=
          secondReset code impede room short endpt candidate opening seq reset
        exact ⟨clock,loss,fast⟩)
      anywhere
      (fun _ _ _ early r calls ↦ tailDeadline code room short early r calls)
      (fun _ _ _ left right r calls brake ↦
        excludeFour code room short opening candidate left right r calls brake)
      (fun _ _ _ r calls ↦ crossing code candidate r calls)
      (fun _ _ _ r calls ↦ walkDeadline code candidate r calls)
      (fun _ _ ↦ fastRelease code select candidate opening)
      (fun _ time ↦ driftDeadline code index candidate time)
  have budget := candidate.budget opening
  rcases covering with ⟨j,start,_,bounds,moving,face⟩ | ⟨nonneg,checks⟩
  · have := eightPrice trace candidate.1
      (rightPrefix code trace calls (fast v f trace) start bounds moving face)
    omega
  obtain ⟨i,hi,escape,late⟩ := necessaryAir code trace calls nonneg candidate opening
  have high : 255 < v (i+1) := by
    rcases escape.2 with ⟨rfl,h,_⟩ | h
    · exact Int.lt_trans (by decide) h
    · omega
  rcases checks with ⟨left,right,ceiling⟩ | specific
  · have g := grounded code impede direction jump stores scroll trace nonneg
      (len := 4) (fun k hk ↦ calls k (by omega)) (by decide) candidate.1 left right
      (fun k lo hi ↦ fast v f trace (k+1) (by omega) (by omega)) ceiling
    have := (g i hi).resolve_left (by simp [escape.1])
    omega
  · have flight := flightFive code trace (air := air)
      (fun j hj ↦ calls j (by omega)) nonneg candidate
    have evidence (urgent : Urgent x a b) : FlightFive v f air ∧ FlightPath x b v f :=
      ⟨flight urgent,(flight urgent).path code trace (fun j hj ↦ calls j (by omega)) nonneg⟩
    have seven (hot) (urgent : Urgent x a b) (linked : LinkedCalls rom v f hot) :=
      flightSeven code trace (air := air) (fun j hj ↦ calls j (by omega))
        nonneg candidate urgent (linked.trace code select animation)
    have full (hot) (urgent : Urgent x a b) (linked : HotCalls rom v f hot) :=
      (hotFlight code select animation trace (air := air) (fun j hj ↦ calls j (by omega))
        nonneg candidate urgent linked).2
    have row (ha : a = 199) (hb : b = 213) (pos : x b ≤ 121872) :
        696 ≤ v 1 ∧ 240 ≤ v 0 ∧ ImpactRestriction rom (v 0) (v 1) ∧
              (∀ saved, AirSelection rom saved (v 1) → 25 ≤ saved) := by
      subst a b
      have urgent : Urgent x 199 213 := .inr (by unfold lost; omega)
      have away : f 3 ≠ 1 := ((flight urgent).2.2 2 (by decide)).2.1
      obtain ⟨first,force⟩ := narrowRelease trace candidate pos away
      exact ⟨first,force,impactRestriction code impede select force first,fun _ h ↦ h.high code select (by omega)⟩
    rcases specific i hi escape late evidence seven full row with
      ⟨rfl,matched⟩ | ⟨left,right,j,hj,choice,contact⟩
    · have := matched.slow code select
      rcases escape.2 with first | later <;> omega
    have pos : 255 < v (j+1) := by
      by_cases later : 2 ≤ j
      · have := fast v f trace (j+1) (by omega) (by omega)
        omega
      rcases choice with rfl | lateMove | urgent
      · exact high
      · contradiction
      have := (flight urgent).2.2 j (by omega)
      omega
    have bounds : 474*256 ≤ x (b+(j+1)) ∧ x (b+(j+1)) < 488*256 := by
      have := remaining trace (j := j+1) (by omega)
      have := firstEight trace (j := j+1) (by omega)
      obtain ⟨_,pushes,_,_,_,_,rise,_⟩ := candidate.1
      omega
    rw [← Nat.add_assoc] at bounds
    have : v (j+1) ≤ 255 := contact.elim
      (fun h ↦ h.slow direction jump stores scroll impede bounds.1 bounds.2)
      (fun h ↦ h.slow direction foot stores scroll blocks bump impede bounds.1 bounds.2)
    omega

/-- Sufficient local conditions for the 4-2 split. Only a contact
that meets the earlier frame rule's numerical requirements needs
a movement sequence and a ceiling certificate. -/
theorem ceilingSplit (code : MotionCode rom) (impede : ImpedeBlock rom)
    (direction : DirectionBlock rom) (jump : JumpCode rom) (stores : Background.ProbeCode rom)
    (scroll : Scroll.Code rom) (path : FourTwo.Search ticks count x)
    (card : Card 19 4 (542 + ticks + 48 + 27 + 48) elapsed)
    (cover : count = 1 → ∀ a b, 50 ≤ a → b+21+6+475 ≤ ticks →
      FreezeSearch.Target x a b →
      466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
      ∃ v f air, Sequence rom x b v f air ∧
        Ceiling rom x b v air) :
    1891 ≤ elapsed := by
  refine FourTwo.split (.inr (.inl ⟨count,x,path,?_⟩)) card
  intro one a b start finish ⟨target,_⟩
  obtain ⟨left,right,v,f,air,seq,ceiling⟩ := cover one a b start finish target
  exact underCeiling code impede direction jump stores scroll seq target left right ceiling

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ceilingSplit
#print axioms Speedrun.Warps.Skid.underCeiling
#print axioms Speedrun.Warps.Skid.FeetContact.slow
#print axioms Speedrun.Warps.Skid.AirContact.slow
#print axioms Speedrun.Warps.Skid.reset
#print axioms Speedrun.Warps.Skid.rightPrefix
#print axioms Speedrun.Warps.Skid.fastAir
#print axioms Speedrun.Warps.Skid.openingRooms
#print axioms Speedrun.Warps.Skid.necessaryAir
#print axioms Speedrun.Warps.Skid.fastRelease
#print axioms Speedrun.Warps.Skid.noWallContact
