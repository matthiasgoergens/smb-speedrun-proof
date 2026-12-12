import Speedrun.WarpRooms

namespace Speedrun.Warps.WorldThree
open WarpGate

/-- Read row 13 object columns in metatiles. Keep the flagpole
and axe codes separate, including the page increment on either. -/
def columns (code : Nat) : List Nat → Nat → List Nat
  | a :: b :: rest, page =>
    if a = 0xfd then [] else
    let next := if 128 ≤ b then (page+1)%256
                else if a%16 = 13 ∧ b < 64 then b%32 else page
    let tail := columns code rest next
    if a%16 = 13 ∧ b%128 = code then (16*next+a/16) :: tail else tail
  | _, _ => []

structure StageData where
  objects : List Nat
  enemies : List Nat

structure Layout where
  second : StageData
  third : StageData
  castle : StageData

def Match (s : StageData) (code col : Nat) :=
  columns code s.objects 0 = [col] ∧ WarpRooms.transfers s.enemies = []

def Valid (l : Layout) :=
  Match l.second 65 209 ∧ Match l.third 65 151 ∧ Match l.castle 66 141

/-- Grant a free completion at the first eligible parser call.
An area transfer could also bypass the rest of the stage. -/
def ClearFor (world : Nat) (s : StageData) (code edge : Nat) :=
  (∃ col ∈ columns code s.objects 0, Parsed edge col) ∨
    ∃ a, (world,a) ∈ WarpRooms.transfers s.enemies

abbrev Clear := ClearFor 3

theorem needed (ok : Match s code col) (h : ClearFor world s code edge) :
    16*(col+1) ≤ edge+384 := by
  unfold ClearFor at h
  rw [ok.1,ok.2] at h
  rcases h with ⟨c,mem,r,t,meter,task⟩ | ⟨_,bad⟩
  · simp at mem
    have := paid meter
    omega
  · contradiction

/-- Ignore 3-1 and all timer conversion in World 3. Allow free
scroll credit anywhere across the three remaining stages. -/
def Visit (l : Layout) (credit frames : Nat) :=
  ∃ a b c pixels ticks,
    Clear l.second 65 a ∧ Clear l.third 65 b ∧ Clear l.castle 66 c ∧
    a+b+c ≤ pixels+credit ∧ Travel 640 pixels ticks ∧
    ticks + 3*154 + 2*136 ≤ frames

theorem visit_bound (ok : Valid l) (h : Visit l credit frames) :
    17494 ≤ 5*frames + 2*credit := by
  obtain ⟨a,b,c,pixels,ticks,x,y,z,cap,move,time⟩ := h
  have := needed ok.1 x
  have := needed ok.2.1 y
  have := needed ok.2.2 z
  have := travel_bound move
  omega

/-- All three markers are the second column of a batch. -/
private theorem second_column (n : Nat) : Parsed (32*n+32) (24+2*n+1) :=
  ⟨0,3,(Meter.batch (r := 0) (.scroll (d := 32) (batches n) (by decide))).tick.tick.tick.tick,
    .inr rfl⟩

/-- With 75 free pixels the relaxed World 3 charge drops by one. -/
theorem boundary (ok : Valid l) : Visit l 75 3469 := by
  refine ⟨2976,2048,1888,6837,2735,.inl ⟨209,?_,second_column 92⟩,
    .inl ⟨151,?_,second_column 63⟩,.inl ⟨141,?_,second_column 58⟩,
    by decide,cruise (by decide),by decide⟩
  · simp [ok.1.1]
  · simp [ok.2.1.1]
  · simp [ok.2.2.1]

/-- Per-frame camera motion. A correction can leave the camera
ahead of Mario. Charge its excess in subpixels. Offscreen or
locked movement places no restriction on player speed. -/
structure Frame where
  x : Int
  edge : Nat
  extra : Nat

def Step (a b : Frame) :=
  a.extra ≤ b.extra ∧
  (b.edge ≤ a.edge ∨
    (b.edge : Int)*256 + b.x%256 ≤ a.edge*256 + a.x%256 + 640 +
      (b.extra : Int) - a.extra)

/-- Ordinary forward scrolling needs no extra credit. -/
theorem ordinary (speed : b.x - a.x ≤ 640)
    (scroll : (b.edge : Int) - a.edge ≤ max 0 (b.x/256 - a.x/256))
    (same : a.extra = b.extra) : Step a b := by
  unfold Step
  omega

/-- A three-pixel update can be free or cost half a pixel,
depending on the entering fraction. -/
example : Step ⟨128,0,0⟩ ⟨768,3,0⟩ ∧
    ¬ Step ⟨0,0,0⟩ ⟨768,3,127⟩ ∧ Step ⟨0,0,0⟩ ⟨768,3,128⟩ := by
  unfold Step
  decide

def Track (edge ticks credit : Nat) :=
  ∃ x y, Runs Step ticks ⟨x,0,0⟩ ⟨y,edge,credit⟩

theorem track_bound (h : Track edge ticks credit) :
    256*edge ≤ 640*ticks + credit + 255 := by
  have amortised {a b : Frame} {n} (p : Runs Step n a b) :
      (b.edge : Int)*256 + b.x%256 + a.extra ≤
        a.edge*256 + a.x%256 + 640*n + b.extra := by
    induction p with
    | zero => simp
    | tick _ step ih => unfold Step at step; omega
  obtain ⟨x,y,p⟩ := h
  have := amortised p
  simp only at this
  omega

/-- Pool corrections across the three stages. Reserve up to 255
subpixels per stage for the unknown starting fractions. -/
theorem from_frames (x : Clear l.second 65 a) (y : Clear l.third 65 b)
    (z : Clear l.castle 66 c) (first : Track a i e) (second : Track b j f)
    (third : Track c k g) (budget : e+f+g ≤ 71*256)
    (clock : i+j+k+3*154+2*136 ≤ frames) : Visit l 74 frames := by
  have := track_bound first
  have := track_bound second
  have := track_bound third
  exact ⟨a,b,c,a+b+c-74,i+j+k,x,y,z,by omega,cruise (by omega),clock⟩

/-- Restore 8-4 with running speed allowed underwater. -/
def stages (w : Nat) :=
  if w = 8 then freeCastle 8 ++ [⟨3260,0,154+680,0⟩] else freeCastle w

def Charge (w frames : Nat) :=
  (w = 3 ∧ ∃ l, Valid l ∧ Visit l 74 frames) ∨
  Paid (stages w) frames ∨
  (w = 1 ∧ Paid [flag 3000 400, ⟨2300,0,542+48,0⟩] frames)

private def cost (w : Nat) := if w = 3 then 3470 else total (stages w)

theorem detour (run : Path Charge 1 ws frames) (other : ws ≠ target) :
    17866 ≤ frames := by
  have bound : ∀ {w n}, Charge w n → cost w ≤ n := by
    rintro w n (⟨rfl,l,ok,h⟩ | h | ⟨rfl,h⟩)
    · have := visit_bound ok h
      change 3470 ≤ n
      omega
    · have := paid_lower h
      unfold cost
      split
      · subst w
        exact Nat.le_trans (by decide +kernel) this
      · exact this
    · exact Nat.le_trans (by decide +kernel) (paid_lower h)
  exact Nat.le_trans (by decide +kernel) (other_bound cost bound run other)

end Speedrun.Warps.WorldThree
#print axioms Speedrun.Warps.WorldThree.from_frames
#print axioms Speedrun.Warps.WorldThree.visit_bound
#print axioms Speedrun.Warps.WorldThree.detour
