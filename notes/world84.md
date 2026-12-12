# The NTSC 8-4 minimum in the movement model

[Speedrun.Warps.AnyPercent.optimal](../Speedrun/AnyPercent.lean)
proves that the model admits 17,865 frames from power-on to axe
contact, that every finishing path costs at least that many frames,
and that equality forces Worlds 1 → 4 → 8. It uses one split record
for the entire direct route. A deliberate delay can change every
later split. The lower bounds must hold for all those continuations.

The [earlier stages](warps.md) cost at least 15,221 frames on that
route. The last castle has no further 21-frame rounding.

| From control to | HappyLee | Maru | Model minimum |
| --- | ---: | ---: | ---: |
| First down pipe | 524 | 525 | 524 |
| Raised pipe | 267 | 270 | 267 |
| Turnaround pipe | 195 | 199 | 195 |
| Underwater side pipe | 696 | 699 | 696 |
| Axe | 278 | 281 | 278 |
| Four transfers | 684 | 684 | 684 |
| **Total** | **2,644** | **2,658** | **2,644** |

[CastlePath.forced](../Speedrun/CastlePath.lean) proves that a tie
requires this sequence of rooms under the assumptions below.
Its `tight_pipe` lemma also forces exact transfer costs along a
tying journey. The raised room must take 267 ticks and the
turnaround 195. Neither room can use the alternative branches.
The model charges at least 48 + 122 ticks for each down pipe and
52 + 122 for the side pipe. It allows arbitrary extra time. The room witnesses are mathematical paths in
relaxed movement constraints. They need not have jointly realisable
inputs. QuickNES independently attains the reference timing.
Neither the emulator replay nor its connection to the model is
verified in Lean.

## Which pipes can win?

The enemy stream selects a destination independently of which
pipe Mario enters. Allow any previously available transfer record,
even after a newer one has been read. The right edge of the screen
is 255 pixels beyond the camera origin. The enemy parser can see
48 more pixels. A record at X therefore needs a camera origin
of at least X − 303 at some point.

| Area | Record X | Earliest camera X | Destination |
| --- | ---: | ---: | --- |
| Castle | 896 | 593 | Restart on page 1 |
| Castle | 1,328 | 1,025 | Raised pipe room on page 7 |
| Castle | 2,128 | 1,825 | Restart |
| Castle | 2,544 | 2,241 | Turnaround room on page 12 |
| Castle | 3,392 | 3,089 | Restart |
| Castle | 3,648 | 3,345 | Underwater |
| Castle | 4,336 | 4,033 | Restart |
| Underwater | 1,056 | 753 | Axe room on page 16 |

The restart at offset 44 follows a page selector at offset 42.
That selector sets both page 16 and the latch at $073B. Bit 7
of the following area byte is set, but the latch suppresses the
second page increment. The previous scanner missed the latch and
placed this record and five later enemies one page too far right.
The earlier comparison test supplied those computed coordinates
directly, so it could not reveal the error. The restart destination
was already available from X = 896.

The ROM theorem `lateLatch` runs from $C144 with offset 42, latch
zero, no pending loop or queued enemy and the land stream pointer.
For slots 0–4 it reaches the comparison at $C1B6 with X = 4,336
regardless of the incoming page. Slot 5 stops at $C163. For slot 0
in World 8, `restartGate` verifies a stall at camera 4,032 and a
transfer to area $E5, page 1 at 4,033. The transfer clears the
latch and advances the offset to 47. Starting at 44 with the latch
artificially cleared reproduces the old X = 4,592.

Run `uv run tools/check_castle_latch.py "$rom"` for the independent
py65 comparison. Both streams were swept from cursor zero with
the camera beyond the ordinary records. All 638 additional calls
passed, covering the eight transfers in all slots with both latch
states, four preceding selectors, slot 5 retries and the injected
clear. The test assumes ordinary entry at $C144. Rewinds, other
entry points and arbitrary changes to page state during play still
need separate treatment.

A `Journey` records every entrance. For ordinary trips the
progress argument charges 2,644 ticks still to go from the start,
2,516 on a restart, 1,950 in the raised room, 1,513 in the
turnaround room, 1,148 underwater and 278 in the axe room.
Each pipe transition plus the remaining charge at its destination
covers the previous charge. A wrong destination costs at least
42 extra ticks. This permits any finite number of wrong pipes.
For a restart the calculation assumes X = 312 and 988 pixels of
remaining movement to the first forward pipe, including loop-back.

### If the first two loops fail

Lean also accepts the following shortcuts via `Journey.skip`.
They have no loop guard requirement. The timing proof still assumes
a speed cap and counts net advances and reversals separately.

* Walk straight to the raised pipe and use it to reach page 12.
  Allow any lip from X = 2,436 onwards, or an earlier one through
  X = 2,124. Require a peak at least 48 pixels beyond the minimum
  camera position for the record. Count the return to the lip.
* Walk straight to the water record from the raised room. Assume
  a 48-pixel lead and the ordinary running bound from rest.
* Walk straight to the water record from the start or restart.
  Here the peak need only reach the minimum camera X. From the start
  assume at most 18 pixels in the first 12 ticks. From a restart
  give full speed immediately. The same openings apply to the
  first shortcut.

All lose at least one tick. `shortcut` constructs a **2,645-tick**
path in the relaxation. It covers 18 pixels in 12 ticks and 3,287
more in 1,315 ticks, enters the water at the very first opportunity,
then pays 170 + 1,148 ticks. This example need not be playable.
An unmodelled way past the **third** loop could reach the axe
without swimming. The proof still depends on excluding that.

### Alternatives to clipping the raised pipe

Only X = 2,436–2,444 before a rewind needs the detailed wall
argument for the move from page 7 to page 12. The ROM stream
between columns 112 and 176 has enterable pipes at columns 132
and 152. Assuming clean banks and writes covered by `Lip.History`,
`raised_bands` puts every other contact at X ≤ 2,124 or X ≥ 2,628.
This includes stale copies of both pipes. After the first rewind
we drop all pipe geometry and grant immediate entry.

The following two lower bounds use a weak opening from X = 1,848.
Allow 12 pixels in eight ticks and 2.5 pixels per tick thereafter.
[`raised_opening`](../Speedrun/CastlePath.lean) derives the first
allowance from eight dash steps from rest, with nine extra pixels
for initial offset or pushes. The last camera advance must pass
the comparison of saved screen X at $0755 against 80. Lean executes
the branch at $AFA2 in the supplied PRG. Assume the saved offset
plus the old camera is no higher than the peak X reached, and
that the camera advances at most four pixels. The peak then leads
the new camera by at least 76 pixels. The eight pixels lost at
startup count towards the outbound cost only.

* **Earlier pipe.** Selecting page 12 needs camera X ≥ 2,241.
  Mario must reach at least 2,317 and return at least 193 pixels.
  Even granting instant reversal, 469 + 193 pixels of travel
  plus eight pixels lost at startup require **268 ticks**.
  The later alias needs 780 pixels of outward travel alone.
* **Rewind.** From entry column 136 the first matching checkpoint
  is at least column 176. The same parser balance and exception
  assumptions as in the turnaround room give camera X ≥ 2,432.
  Mario must reach at least 2,508. Covering 660 pixels with the
  opening allowance again requires **268 ticks**. The arithmetic
  bound is tight in the relaxation. The ordinary clip takes 267.

The generated theorems `raisedOther` and `rewindRaised` supply
the corresponding room costs. They assume the relevant camera,
parser and movement histories belong to the same play. They leave
the reachability of a faster clip in the ordinary band open.

The QuickNES check holds each of the 16 combinations of A, B,
Left and Right for the opening eight ticks after frame 15,915.
The largest peak X was 1,849.875 with B and Right. In a separate
test on the loop branch, hold each mask for 40 ticks after frame
16,240 and resume B and Right. All 16 variants rewound after
345–404 ticks with peaks 105–121 pixels ahead of the last camera.
These tests share a prefix and do not cover arbitrary input.
The script prints each mask and opening peak, then the rewind
frame, camera, peak X and difference for the late edit.

### Pipe entrances in the turnaround room

Before a rewind, the ordinary turnaround uses X = 3,396–3,404. The later pipe starts
at X = 3,648. The ROM shows enterable pipes in columns 212, 228
and 266 in the suffix from page 12. `bands` uses the two foot probes
and the [buffer history](../Speedrun/Lip.lean) for these columns.
Even with old tiles restored in either buffer bank, other entrances
are at X ≤ 3,244 or X ≥ 3,652. This assumes clean initial banks and
no other source of left lips. The earlier aliases require returning
from a peak at least 96 pixels beyond the water record's minimum
camera X. This costs at least 204 ticks. The far pipe costs at least
210 even from a running start. Neither needs the braking argument.

A rewind can change the suffix. Starting at offset 64 on page 11
gives columns 196, 212 and 250. In a synthetic test, column 250 can
supply a buffer alias at X = 3,492. Granting this at entry would let
the separate travel and contact checks pass at 146 ticks
(`premature_restart`). This is no claim of a playable route.

Instead, `rewindTurn` checks the ROM comparisons at any of the
eleven maze table indices. World 8 matches columns 96, 176 or 256.
Assume the parser stays at or beyond its entry column 216 until
the first rewind. Column 256 requires camera X ≥ 3,712 by the
parser balance. From X = 3,072, allowing three pixels per tick
on average through that checkpoint gives **214 ticks**. Even free
water entry thereafter loses 19 ticks to the 195-tick turnaround.
The arithmetic relaxation attains 214. The ROM implication assumes
the comparison and parser snapshots correspond, column low byte
zero, a metered history with at most 21 exceptions, and the camera
travel bound. The global route proof accepts this case through
`RewoundTurn`. It still assumes the room histories cover play.

The replay check holds every combination of A, B, Left and Right
for 40 frames after frame 16,684 on the loop branch, then holds
B and Right. These are related tests with a shared prefix. All
rewound on frames 16,707–16,758 (355–406 ticks after entry).
Each `turn` line reports the mask or route, exit frame, peak
camera X before exit, exit column and player mode. The ordinary,
retry and far branches enter pipes without rewinding. The clean
lip check ends at the first rewind.

### Local code and replay checks

After `lake build`, run the following. Omit the optional replay
arguments to use just the ROM.

```sh
nice ionice -c 3 uv run tools/check_castle_path.py ROM --replay CORE HAPPY.fm2
```

The generated Lean file proves `axeOptimal` and `inputOptimal`
using the supplied PRG. The first gives 17,865 frames and forces
the world order on a tie. The second gives 17,844 frames with
the additional [final jump assumptions](last-input.md).

`JourneyWith Flow Pick` uses parser histories for the ordinary
camera limits and ROM comparisons for every transfer. The explicit
shortcuts still skip the first two loop checks. `journey_iff` proves
equivalence with the abstract castle model for **every** starting
room, time and room sequence. `run_iff` carries this through to the
world orders and full-game times. The forward direction uses the
allocation, collision and parser arguments below. For the reverse
direction, choose a synthetic aligned load, scroll to the requested
camera position and supply a comparison state for each transfer
at the first camera position that admits it. These are independent witnesses. They
show that this change preserves the options in the relaxation.
There is no proof that a single input stream realises them.

The temporary Lean proof checks both area pointers, transfer
streams, lip columns, three loop commands and the axe at column
301. Starting at $C164, it bounds the temporary lookahead. It
checks both routes through the comparisons at $C1B6 and $C1CB.
This assumes the correct record position in the selected enemy
slot, the low byte in A, stable screen coordinates and preservation
of the temporary values. Correct parsing across reloads, increments,
skips and rewinds is still an assumption. The exact room entry
coordinates and transfer durations also remain assumptions.

The World 8 checks at parser pages 6, 11 and 16 start at $C0CC.
With a nonzero loop flag and column zero, Lean proves the call to
$C08C if the low Y byte differs from 240 or the movement state
differs from zero. The routine subtracts four from the camera
page modulo 256. The independent py65 test covers all 65,536 pairs
at each page. Only (240, 0) bypassed the rewind. A cleared flag
or nonzero column also bypassed it. This does not establish that
the exceptional pair is reachable in normal play. The same test
checked all eight transfer coordinates at camera X = 0–5,000 for
each of six slots. All 240,048 outcomes matched.

For the ordinary route the local theorem `fence` uses the scroll
history below. An advance from a checkpoint requires a missed
rewind. Lean rules this out under the following conditions.

* Assume ordinary player collision handling at $DC64 with engine
  state 8 and collisions enabled. On the early return path Lean
  proves a nonzero movement state. Assume this state and Y persist
  until dispatch. The tile path requires Y below 207. Allow any
  subsequent movement state and any number of floor alignments at
  $DD47, assuming no other changes to Y. Lean proves each alignment
  can only decrease Y or leave it unchanged.
* Assume an enemy sweep before crossing, with the pending task
  byte preserved. Lean derives that the column increments on task
  1 or 5 and that a vacant slot then calls the loop check.
  At all three checkpoints the proof derives a vacancy under
  the allocation assumptions below.
* Assume an ordered traversal of the object records as described
  below. Lean derives a nonzero loop flag from this traversal.

The py65 checks cover 50,176 collision inputs, all 256 alignment
inputs and 3,072 dispatcher inputs. With collisions disabled, the
synthetic (240, 0) control bypasses the rewind on page 16. With
collisions enabled the same starting pair causes a rewind.

### How far can the camera get ahead?

[CastleMeter](../Speedrun/CastleMeter.lean) starts with zero
scroll remainder and no pending tasks. The parser starts 24
columns ahead of the camera and at or before the checkpoint.
A rewind subtracts 64 columns and 1,024 camera pixels together.
Spending 32 scroll pixels starts eight tasks. Tasks 5 and 1 each
advance one column. For camera X, column C, remainder R and task T,
Lean proves exact accounting throughout the history.

```
X + 384 = 16 C + R + 16 ceil(T / 4)
```

Charge the outstanding delay D for every pixel scrolled during
a missed task opportunity. On a serviced task with d pixels of
scroll, reduce D by 4 − d down to zero. A free gate with no task
and insufficient credit to start another batch clears the delay.
Assume d ≤ 4 on serviced frames. Then R + 4 T ≤ 31 + D. Rounding
up the task count to a whole column costs at most 12 more pixels.
With D ≤ 84, the camera excess X + 384 − 16 C is at most 127.
This implies X below 1,280, 2,560 or 3,840 respectively. Finishing
without entering the final room would require the axe marker at
4,816 within 640 pixels of the camera. Even the third limit
precludes this.

The local theorems `clockMinimum` and `clockInput` give the global
lower bounds with a sufficient per-frame condition in place of
the delay assumption. Allow up to four pixels of scroll per frame.
Charge at most 21 scrolling frames per history for a missing gate
or a queue selector that may have changed since reset. Rewinds
retain the count. Each exception can add at most four pixels to D.
A non-scrolling pause is free. This count has no connection to
the 21-frame level timer.

The ROM proof checks the queue reset at $80C6, the scroll gate
at $AF6F, the task dispatch and decrement, and the column routine
at $92DB. The gate blocks when $0773 is six. With no pending
task the signed comparison accepts credit 32–159. The invariant
bounds credit before the comparison by 119, excluding byte wrap
and the unexpected rejection at 160. The py65 tests cover 4,096
gate cases and all 4,096 page and column pairs including rollover.

This assumes the scrolling increment reaches $073D, the helper
projections preserve the relevant bytes, the unwrapped column
tracks the page and column writes, and a rewind does not underflow.
The exception count remains an assumption. For example, removing
a coin can select the secondary queue at $8A5D after reset. A
22nd exception does not by itself imply that a shortcut exists.

### Can the castle proof dispense with the stall limit?

Yes. The generated Lean theorems `freeOptimal` and `freeInputOptimal`
give the same minima of 17,865 to the axe and 17,844 to last input
with no bound on scrolling stalls in 8-4. The last-input witness
touches the axe at 17,866. The earlier camera argument remains a
separate sufficient condition.

[CastleUncapped](../Speedrun/CastleUncapped.lean) allows any camera
position for the ROM transfer test. The five shortcut pairs must
still pay the bypass movement costs. For other pairs Lean constructs
a camera witness within the old limits that preserves eligibility
and can only relax the return-distance requirement. This changes
the witness used in the proof, never the actual recorded camera.

For the finish, [the ROM proof](../tools/castle-path.lean.in)
checks that the draw routine at $9A09 with object index 2 supplies
$C5. Of all 256 possible bytes arriving at $DD26, exactly this one
branches to the victory routine at $DE0E and writes mode 2, task 0.
The py65 checks also exercise indices 3 and 4 for the chain and bridge.
Assume the compared byte came from the collision buffer and that
victory requires this path. [AxeTile](../Speedrun/AxeTile.lean)
starts with clear cells and saved slots. It allows arbitrary writes
of other values, stale cells and two saved blocks that can be restored
at any time. Every fresh $C5 must come from an axe record in this
room. The proof does not verify every possible RAM writer.

The underwater stream has no axe. The castle stream has one at
column 301. Assume each axe draw descends from a fresh activation
in this room with the correct area pointer. This excludes an
already active axe inherited from another room.

[ObjectPage](../Speedrun/ObjectPage.lean) follows the two-byte
records from the last load or rewind. A fresh load starts at byte
zero with page and latch zero. Allow arbitrarily many visits to
a pair and allow skipping it without rendering after preparation.
Lean proves repeated visits cannot add a second page. The separate
`pageUpdate` check runs the ROM arithmetic from $9522 through $9530
and the page selection from $9530. It relocates the input pair to
offset zero and treats $9554, $955D and $956E as fragment exits.
It agrees with `prepare` for every byte pair, page and latch.
`nextPair` checks the two increments and latch clear at $9589.
Assume the reads use the correct pair, every consumed pair has been
prepared, and no other writes change these fields between steps.

For the last rewind, `resetCursor` executes $C0AE with Y equal to
8, 9 or 10. The first two restart at bytes 10 and 38. A page
selector in the remaining stream makes the incoming page irrelevant.
The third restarts at byte 64. The rewind subtracts four and the
remaining records add six. In `resetBoundary` synthetic starting
pages 13 and 254 yield axe pages 15 and 0. The following argument
rules out both starting pages under the parser assumptions.

[RewindPage](../Speedrun/RewindPage.lean) starts after the loop
marker at byte 78. Assume the cursor consumed this marker, the
remaining free-slot comparisons use normal mode ($0728 zero),
and they happen no later than parser page 15. The ROM branches
at $955D and $961D force the cursor past a record on an earlier
page and prevent it advancing past a later one. Allow either
outcome on equal pages. Four such comparisons on page 15 suffice.
If the object page stays below 15, each comparison consumes a
pair. Offsets 84 and 86 each increment the page, so four visits
from byte 80 raise even a starting page of 13 to 15. A record on
page 16 cannot be consumed. Repeated reads leave the page unchanged.

Alternatively, `lastOpportunity` uses the last slot of the three
area objects, slot zero. Assume the marker was consumed by the
start of page 15 and the slot has fewer than 16 occupied ticks
remaining at that point. Account for completed columns until its
first free final visit. Busy visits decrement $0730 as in $9571.
A free slot in normal mode compares the current pair. Skipping a
behind record increments $0729 from zero. Lean runs the slot
initialisation at $950A, then resumes at $955D. Assume preparation
between these fragments preserves the cleared flag, slot index
and free timer. The proof follows the call to $9589, checks that
the cursor helper preserves the flag and follows the return to
$9571. The ROM branches back to $9508 for another sweep. A completed
free visit must therefore have reached at least page 15. Lean
checks the countdown and proves the object page never decreases
over these visits. This argument assumes every completed column
includes the final slot and that no other timer writes intervene.
The CPU test varies all 256 timer bytes and both skip outcomes.

By induction over any number of rewinds, `resetRange` proves the
page before the third type of rewind is 15 or 16. It restarts at
11 or 12, placing the next loop marker at 13 or 14. The axe is
at cursor 104 on page 17 or 18. The py65 checks exercise all 768
reset index and page combinations, 495 trials of page preparation
and cursor advance, and 1,440 unequal-page comparisons across
15 offsets with both incoming carry values.

Lean executes $961D up to $9656. It proves that activation requires
the parser page to match the object page, column 13 within that
page and $0728 zero. The row-14 exception cannot activate this
record. With the decoded object page fixed at 18, the py65 test
accepts just one of 8,192 page, column and skip-flag combinations.

Outside the final room, start no later than the room checkpoint
with task zero. Allow
rewinds of 64 columns and any number of parser calls with arbitrary
scroll credit and queue selection, even after byte wrap. Assume
column advances follow the dispatch and pass the same loop checks
as above. Lean proves that only tasks 1 and 5 can advance the
column and neither can cross the checkpoint at 96, 176 or 256.
This excludes a premature axe even if Mario gets far ahead of
the parser. The final room still uses the movement bound below.

### What would it take to skip the third loop?

The [mapped route proof](../tools/third-loop.lean.in) uses only
page 16 to rule out an early axe. It allows both earlier loop
checks to fail completely. It still uses the axe record, rewind
cursor, buffer origin and victory assumptions above. A fresh
activation outside the last room would need column 285 or 301.

[ThirdLoop.crossing](../Speedrun/ThirdLoop.lean) starts with an
even cursor at or before 256 and task zero. The two increments
in each eight-task batch preserve column parity relative to the
pending task, even after a 64-column rewind. At column 256 the
parser must run tasks **0, 7, 6, 5** before reaching 257. Stalls
can insert more frames. Task 7 skips the loop check. A crossing
requires misses on all three other tasks. The synthetic theorem
`boundary` reaches 257 from 254 if all three misses are granted.

For each putative early axe source, `Third.Reached` selects one
of 0, 6 or 5. When the parser runs that task at 256 without
rewinding, require the preceding sweep with the same task,
world, page and column, the player and flag evidence above, and
a vacancy at dispatch. All other sweeps may fail arbitrarily.
Lean checks that the selected sweep would have called the rewind
instead. This includes a rewind on task 5 followed by a column
increment in the same frame. The proof still needs the selected
sweep assumptions to hold for all relevant executions.

The diagnostic theorem `Third.bypass` drops the vacancy requirement.
Assume recorded sweeps with the task byte preserved and the same
flag, player and dispatch checks at any vacancy. A crossing then
requires a sweep for **each** of tasks 0, 6 and 5 with all six
live bytes nonzero at their respective dispatches. This gives 18
occupied dispatches. A single RAM snapshot can miss changes during
a sweep. If the two upper live bytes each have a cause as modelled
below, they must both be charged as queued allocations on each
of those sweeps. One allocation can persist across several sweeps.

There are four ways to establish the vacancy. Observe any free
slot at its dispatch, use the slot 5 allocation argument below,
prove slot 4 free by early queue service, or account for the
last writers of slots 4 and 5 with
[Plant.opening](../tools/third-plant.lean.in). The last option
allows a surviving queued launch in **either** slot. Lean bounds
the number of launches using a forward pass through the object
stream and a separate argument for fish surviving a rewind.
The ordinary fish cap excludes both slots. Other ordinary records
must meet the stream and screen restrictions below. A plant can
use slot 4 but cannot use slot 5.

For a plant in slot 4, the ROM helper at $9BCB and the addition
at $9907 place it eight pixels into its column. The last of the
four sites is column 228, hence X at most 3656. Assume the plant
does not move right. At camera origins **3673–3782** the left
cutoff at $D67A is the origin minus 16. Lean checks the branch
and the clear at $C998. The upper endpoint matters. At 3783 the
low-byte addition carries and the cutoff becomes the origin
minus 271. The last plant survives there.

`Plant.Trail` starts by camera 3672 after the last plant allocation.
Allow clears, ordinary spawn checks and fish attempts. Assume
an occupied slot still follows the plant path at sampled checks,
with no other live-byte changes. Successive samples can advance
up to 110 pixels. The scroll balance at column 256 implies an
origin of at least 3712, with no fixed stall budget. Require a
last sample at most 39 pixels behind this camera. The trail must
then have passed through the removal interval. This assumption
excludes skipped cleanup over the whole interval and late refills.

### Can two queued fish keep both slots busy?

[Fish.single](../tools/third-queue.lean.in) checks the 55 object
pairs. Only offsets 74 and 82 dispatch to the queue writer, for
commands 20 and 24 respectively. The scan checks **types** in slots
4 down to 0, ignoring occupancy and slot 5. A fresh activation
advances the cursor by two and leaves the object timer free.
The sum of launches consumed, a pending command 20 and a cursor
still able to reach offset 74 stays at most one. Lean also admits
a synthetic launch into slot 5.

This assumes a forward cursor, no initial pending 20 or cached
fish command, and coverage of activations, timer changes and queue
effects by the history. A stale busy record can repeat the command.
A rewind can also make it available again. The reset clears slots
0 through 4, leaving slot 5 as a possible survivor.

[Third.noCarry](../tools/third-loop.lean.in) treats a downward fish
left over from the preceding column 256 rewind. Under the projected
[gravity rules](../Speedrun/FishLife.lean) at most 234 updates
leave it below 512 pixels. Adding 16 to the speed fraction can
wrap without carry. For slow fish this loss requires a low Y byte
from 1 through 15, using target 15 from the cartridge.
Lean proves the arithmetic implication. Applying the formula to
every live fish, excluding upward motion and ensuring cleanup by
the sweep after a page exit remain assumptions.

The prior camera is at most 3712 + 43 + parser delay budget.
The returning camera is at least 3712. Allow four pixels per
update, including one last update crossing the page. Assume the
prior delay budget plus extra camera pixels without these updates
is at most 40. The total allowance is 43 + 40 + 4 × 235 = 1023,
one pixel short of the 1024 needed. This argument does not cover
arbitrary skipped updates or an untracked writer.

The queue test checks 8192 type and occupancy combinations and
1536 timer cases, plus stale and rewind controls. The CPU test
compares 52,864 updates at $CEF0 with the byte formula. Of these,
50,049 stay below page 2, including 1840 fraction wraps. The
QuickNES test starts from frame 16,706 of the edited repeat replay.
The input-only control returns 462 frames later. A synthetic fish
at Y 120 with zero speed clears after 132 frames, also under all
16 combinations of A, B, Left and Right for the first 40 frames.
Some edits never return during the replay. Thirty more position
and speed pairs clear in 2 to 178 frames. These interventions
test the model without establishing input reachability.

Run the following checks with the same NTSC inputs used below.

```sh
uv run tools/check_third_queue.py "$rom"
uv run tools/check_fish_cpu.py "$rom"
uv run tools/check_fish_life.py "$core" "$rom" "$happy"
uv run tools/check_third_loop.py "$rom"
uv run tools/check_third_replay.py "$core" "$rom" "$happy"
```

The py65 check varied all 64 masks on each of the four tasks,
with and without a queued stop. It ran the slot sweep, gate and
task dispatch and omitted non-column task bodies. Of 512 isolated
mask edits, 134 crossed. With the edit retained, only the eight
all-live controls crossed. All 6,112 placement and cleanup cases
matched, including every possible slot 5 live byte at the four
camera boundaries.

The QuickNES checkpoint uses the input edit that runs past the
water pipe. At frame 16,706 the camera is 3729 with credit 17
and all six slots empty. The input-only control rewinds on
16,707. Injecting six on-screen type $0D enemies once allows
column 257 on 16,715. Putting slot 4 at the real last pipe
instead clears it on 16,707 and forces a rewind on 16,708.
Setting live bytes and types alone also fails on 16,708.

Across nine sweeps and six choices of slot, all 54 persistent
vacancies rewound. The six one-sweep vacancies on task 7 crossed
and the other 48 rewound. A task 5 rewind ended at column 193,
including the same-frame increment. These interventions share
one checkpoint. No input-only bypass was demonstrated.

### Can a fish left in slot 5 survive indefinitely?

For [Third.fourthFree](../tools/third-loop.lean.in) it may.
The proof imposes no motion or cleanup rule on that occupant.
It checks the cause of the live byte in slot 4 alone. As above,
an ordinary allocation cannot keep it busy at the checkpoint.
A queued launch would have to appear in the current passage's log.

* `issueColumn` follows the dry object stream from offset 64 on
  page 12. The page latch places the fish command at offset 74
  on page 13. The activation test at $961D requires low column 13,
  giving **221**.
* Allow up to six more columns before a sweep services the queue.
  Under the pre-launch assumptions below, only sites 195, 204 and
  212 can have added occupants. Lean proves at most three. At
  column 228 the fourth site becomes available. The theorem
  `boundary` admits four allocations there.
* Sample the first four slots individually at $C047. Charge each
  occupied dispatch before the first vacancy against the population
  bound. This assumes no refill or duplication that would make the
  prefix count exceed that bound. Later dispatches are unrestricted.
  Lean derives a first vacancy in slots 0 through 3.
* Assume the pending byte there is 20. On odd columns the projected
  parser phase excludes task 7 and the loop test cannot rewind.
  Alternatively supply the task and loop guards directly.
  Lean checks the path through $C053, $C0CC and $C12F to the live
  byte write and queue clear. Record that launch in the same
  forward history used by `Fish.single`. That leaves no second
  launch for slot 4.

The following sections derive population and timing bounds from
the pipe and game loop code under explicit projections. The
lifetime argument above remains available when early service is
unknown.

Run the CPU grid with the World ROM and the replay with the
instrumented QuickNES build described under Instruction traces.

```sh
uv run tools/check_early_queue.py "$rom"
uv run tools/check_early_replay.py "$traced/quicknes_libretro.so" "$rom" "$happy"
```

The CPU grid crosses 64 occupancy masks with seven columns, two
loop flags and tasks 1, 5 and 7. Tasks 1 and 5 consumed the command
at the first vacancy in slots 0 to 3 in 840 of 896 cases each.
The other 56 had all four occupied. Task 7 skipped all 896.
With three lower slots busy and the flag set, all 256 slot 5 byte
values gave a launch at column 224 and a rewind first at 256.

QuickNES starts from frame 16,393 of the repeat replay. Try each
A/B/Left/Right mask starting there or 32 frames later for up to
12 frames. Ten early edits ended the 120-frame window at column
220. The other 22 edits and the unedited continuation reached
column 221, queued on frames 16,434–16,437 and launched on task 3
in slot 0 on the next frame. Repeat those 23 cases with synthetic
slot 5 occupants. Rising and defeated states preserved the launch
index. Forcing three or four busy lower slots changed it to 3 or
4 respectively. These interventions share a checkpoint and do not
establish that those RAM contents are reachable through inputs.

### Can a pipe allocate twice?

[Pipe.accounting](../tools/third-pipes.lean.in) gives the timed
sweep a way to establish its population bound without assuming
one allocation per distinct site. Start at offset 64 on page 12.
The [page latch](../Speedrun/PairPage.lean) permits repeated reads.
Filter the prepared pairs by the ROM decoder's dispatch to $98E5.
Before column 256 the activation check at $961D leaves these sites.

| Offset | Column | Before the command at 221 |
| ---: | ---: | :--- |
| 64 | 195 | Yes |
| 68 | 204 | Yes |
| 70 | 212 | Yes |
| 80 | 228 | No |

For a fresh record, $9656 saves the cursor and $9589 advances
it by two. The timer initially has its high bit set. The call
through $9939 gives $9BAF a Y register of 1. The routine stores
1 and the caller at $9573 decrements it to 0. A cached visit with
0 skips the allocator at $98FA and leaves 255 after decrement.
The proof even allows indefinite reuse of any prior busy result.
No such result can reach the allocator. The increasing cursor
prevents a fresh allocation at an already counted site.

Count the slots written, keeping duplicates and cleared slots in
the list. [Pipe.covered](../tools/third-pipes.lean.in) checks the
indexed stores at $9913 through $9917. They set just the selected
live byte among the six. Starting with slots 0 through 4 empty,
allow arbitrary removals and changes to nonzero flags. An occupied
lower slot at dispatch must then occur in the list. Slot 5 may
start occupied. The timed example checks three new draws, three
cached draws, writes to slots 0 through 2 and a launch in slot 3.

A rewind can carry a busy record into a new passage.
[Pipe.safe](../tools/third-pipes.lean.in) follows one object slot
from a cleared timer through any number of page-16 rewinds.
The decrements at $9021 leave 255. The rewind at $C08C changes
the cursor but preserves both the saved offset and timer. When
the timer is busy, $9595 selects the saved offset. Other handlers
may leave arbitrary timers, but a fresh pipe replaces their offset
and leaves 0. Hence a busy pipe always has timer 0. The example
`carriedExample` consumes such a record before any new draw and
rules out timer 1 at offset 64.

The proof assumes one forward passage between rewinds, a stable
room pointer, a cleared timer before $9021 and preservation of the
saved offset and timer between the checked code segments. Each
carried record needs a history covering its changes since load.
The model projects at most one slot write per allocator call.
All relevant writers must be accounted for, including any effects
of handlers outside those segments. The live-byte history must
cover the same writes as the object history. Direct population
evidence remains an alternative.

```sh
uv run tools/check_pipe_reset.py "$rom"
uv run tools/check_pipe_timer.py "$rom"
uv run tools/check_pipe_replay.py "$traced/quicknes_libretro.so" "$rom" "$happy"
```

The reset test pairs 512 synthetic room loads and rewinds, cycling
all 256 timer bytes through each of three slots for two sets of
offsets. All loads cleared the offsets and left timers at 255.
All rewinds preserved all six bytes through enemy removal at $D071.
For each of four pipe offsets and three slots, forcing timer 1
before rewind spawned a plant afterwards. Timer 0 never did.
These are CPU fixtures with injected RAM.

The timer test crosses four pipe records, three object slots, 64
occupancy masks and all 128 free timer values. None of the 98,304
pairs allocated on the second draw. Forcing a cached timer of 1
gave two allocations in 624 of 768 pairs. The other 144 lacked a
second vacancy. All 768 World 1-1 controls suppressed allocation.

The QuickNES test starts immediately after the rewind on frame
16,707. Keep the repeat input or hold each A/B/Left/Right mask for
12 frames. Stop at launch or after 300 frames. All 17 branches
showed three writes and three cached draws with the predicted
timers. Eight launched in slot 0 at 16,896 and two at 16,899.
The other seven ended at column 220. These share a checkpoint.

### When must the sweep run?

[Third.timely](../tools/third-loop.lean.in) gives a second way to
establish early service. In this projection the first ordinary
sweep runs **in column 221 itself, on task 3**. No numerical delay
assumption is needed. Pauses and early returns may last arbitrarily
long. The argument applies to paths that subsequently get past 221.

* [SweepClock.afterIssue](../Speedrun/SweepClock.lean) combines the
  odd-column phase with the checked parser dispatch to $93FC.
  The incoming task must be 4. The decrement at $92BF leaves 3
  without changing the column.
* A small control-flow interpreter reads $AEF6 through $AF0F from
  the cartridge. Either the mode check returns before the parser
  or the loop calls $C047 with X from 0 through 5 in order before
  reaching $AF10. The two branch outcomes are checked in Lean.
  Changing the slot limit to three or branching over the loop
  changes the visit list. The interpreter assumes normal helper
  returns and preservation of the slot index across calls.
* `SweepClock.deadline` records each sweep before granting arbitrary
  subsequent parser progress. A return without a sweep preserves
  column and task. Thus even granting a jump to the end after
  one sweep cannot avoid the first six dispatches. `Capture`
  still assumes the task, column and pending 20 survive until
  the first vacancy, the population accounting above and faithful
  recording of consumption. `exampleTimed` checks a synthetic
  history with an early return, three plants and slot 5 occupied.

There is another parser caller at $86E9 during screen construction.
[ScreenSetup.setupBound](../Speedrun/ScreenSetup.lean) starts at
page 12 or earlier, low column zero, task zero. The cartridge sets
the batch counter to 11 at $902A. Each batch has eight calls and
two increments. The continuation test decrements the counter only
when the task returns to zero. With k the counter and t the task,
Lean bounds the current column plus 2k plus the increments left
in this batch by 216. A fresh task zero counts as two increments.
This excludes issue at 221 during such a build. Assume the projected
task, counter and column updates cover all writes, with no re-entry
after the negative-counter exit.

The model excludes victory mode, a new area load between issue
and dispatch, and untracked control flow. The distinction matters.
A synthetic setup **starting at 221** on task 4 advances to 222
with the command pending and no sweep. Victory mode can also call
the gate at $83EC before dispatching slot 0 alone. Neither control
establishes a playable bypass.

Run `uv run tools/check_sweep_clock.py "$rom"` for the CPU checks.
They execute the parser and selected NMI code with sprite waits
disabled, omitting most of the prologue. All 1,024 timer and pause
cases and 384 occupancy and score cases preserved sweep order.
They include synthetic incoming task 8, which leaves task 7 and
skips consumption. The odd-column proof excludes that phase.

For setup the test checks all 96 calls at each of pages 0 through
12 using an empty object stream, then the dry stream at 0 and 12.
The page 12 run ended at 216. The empty stream uses the cartridge
terminator because the tile buffer overwrote an earlier RAM fixture
at $0610. An exploratory dry-stream start at page 2 failed to finish
the first task within 40,000 instructions in the catch-up loop.
The setup theorem bounds entries even when a handler never returns.
It gives no termination guarantee.

### Can enemies fill all six slots?

The ROM visits slots 0 through 5 at $AF01–$AF0F. The local theorem
`scheduled` checks the initial dispatch and each return to the
call site, assuming the two subroutines return with X preserved.
A rewind can happen on an earlier dispatch. For a sweep that would
cross a checkpoint without rewinding, `available` uses the last dispatch.

At $C150 an ordinary record can pass the slot 5 filter only for
type $2E. Lean checks that no byte of the 58-byte castle enemy
stream has this type in its low six bits. This allows even a
misaligned read with the second byte inside the stream. Assume
row 14 takes the transfer path and the terminator ends the stream.
Grouped spawns have a separate slot cap at $C753. The early rooms
allow any number of ordinary, grouped and plant allocations.
Start with slot 5 clear and assume no unaccounted writes, including
power-ups, vines, duplicated enemies or a stray queued launch.

The py65 tests vary all 256 first bytes, 57 offsets and six slots
at $C150. A synthetic stream with all 256 possible second bytes
checks that the type exception works. The group search runs on all
64 occupancy masks.

Slot 5 has a live byte at $14. Ordinary flying fish cannot set it
through the spawn at $C540. The test at $C4BC limits those spawns
to slots 0–2 or 0–3 depending on $06CC. Plants can use slot 4,
but the allocator exits when the index reaches 5. The queued
fish command is different. It sets the live byte at $C138 **before**
the fish limit runs. With the lower five slots full this can leave
slot 5 occupied. The queued end command clears its slot at $C7CE.

The proof for the page 12 entrance uses the following assumptions.

* Start empty. Before the queued fish launch, each plant can add
  one occupant per distinct vertical pipe. Allow arbitrary removals.
  Lean extracts four sites including decorative pipes, at columns
  195, 204, 212 and 228. The launch at 221 may be delayed even past
  the fourth site. Assume it passes only occupied slots. Then the
  launch must use an index below 5.
* Model ordinary enemy allocation by the stream positions and both
  comparisons at $C1B6 and $C1CB. Require a screen right edge of at
  least 3,072 and the same lookahead assumptions as for transfers.
  If the edge is below 4,320, even 48 pixels of lookahead cannot
  reach the next ordinary record at 4,368. Otherwise assume that
  before launch the ordinary record comes from the first 47 bytes
  of the stream. Lean checks their last ordinary position is 2,512,
  already behind the screen. This alternative needs no camera cap.
* Account for all changes to the last live byte through these
  allocations, ordinary fish, completed end commands or clears.
  Assume the plant search and fish test use the slot subsequently
  written. A second queued launch needs its own pre-launch population
  justification. Unmodelled writes, enemies carried from another
  room and corrupted cursors remain outside this argument.

The py65 tests cover all 64 plant occupancy masks, 1,536 fish
limit cases, 48 queued launches and stops, and all 256 starting
X bytes for the caller loop. A control with five live slots and
one vacancy reaches the rewind on slot 5. With all six marked
live, none of the six dispatches reaches it. These controls
initialise RAM directly and make no claim of input reachability.

### Can repeated decoding clear the loop flag?

The loop commands at columns 52, 126 and 227 start at byte offsets
18, 42 and 78 from $A3FC. The parser can read the same command
on several columns and in several object slots before it advances
the cursor. Every read of this kind increments $0745, even with
the page bit set on the last command. The 256th increment wraps
the byte to zero.

The local theorem `readLoop` executes $959D through the instruction
before $95DD on each of these records. For additional visits,
`decodeFlag` allows any Y register at $95D2, even beyond the end
of the stream. The result is either unchanged or incremented once.
The py65 checks cover all 65,536 offset and initial byte pairs,
then 256 consecutive reads of each target from $959D.

For each checkpoint, assume a suffix starting with zero flag and
cursor at or before the corresponding record. The cursor passes
that record in two-byte steps. Other records may be skipped.
Consuming the target requires entering the decoder with its first
byte selected. Account for all flag writes through these visits
and allow up to 240 decoder calls. This budget corresponds to
three slots per column over five pages. The proof permits any
distribution of those calls. Lean proves the flag is positive
under these assumptions. It remains to prove from the full parser
that the cursor cannot skip the target, that repeated passes fit
the budget and that no other writes intervene.

### Checkpoint replays

QuickNES replays from power-on with the published NTSC prefix.
The first rewind is on the reference path. Two input changes skip
the usual pipes to exercise the remaining rewinds. Here are the
before and after camera positions and the pre-frame flag, Y and
movement state.

| Page | Frame | Camera X | Flag | Y | State |
| --- | ---: | --- | ---: | ---: | ---: |
| 6 | 15,739 | 1,170 → 149 | 3 | 105 | 1 |
| 11 | 16,260 | 2,450 → 1,429 | 11 | 176 | 0 |
| 16 | 16,707 | 3,729 → 2,708 | 12 | 128 | 0 |

The maximum observed camera excess was 39 pixels on each checked
prefix. Two further controller schedules exercise alternative pipes.
Braking one tick earlier kept the peak camera X at 3,342. Entering
at X = 3,403 returned Mario to X = 312 after 170 ticks. Continuing
right and jumping again reached the far pipe at X = 3,652 after
268 movement ticks. It gave control underwater at X = 56 after
another 170. The schedules were found by exploring input changes
and then replayed without save states. They test specific cases.

### Instruction traces

Use a second clean checkout of the [pinned core](../tools/README.md)
at `$traced` and the stock shared library at `$core`.

```sh
nice ionice -c 3 git -C "$traced" apply --unidiff-zero "$PWD/tools/quicknes-loop.patch"
nice ionice -c 3 make --directory="$traced" --jobs=3
nice ionice -c 3 uv run tools/check_loop_trace.py "$core" \
  "$traced/quicknes_libretro.so" "$rom" "$happy" > /tmp/loop.log
```

The five paths above and a fall control are joined by 32 edits to
the page 16 approach. Hold each A/B/Left/Right combination for 40
ticks after frame 16,573 or 16,684, then B+Right for 200 ticks.
The first group all missed the final check and the second all
reached it. These exploratory outcomes are now regression checks.
Two more controls test the axe. Holding Left for 110 ticks after
17,755 prevents the draw. Holding B+Right for 105 ticks after
17,760 draws the axe at 17,771 and leaves it in the buffer.
The original draws it at 17,771 and hits it at 17,865. The trace
checks object offset 105 in column 301, staging row 6, the write
to $056D and the collision read there before the mode change.
No other stream drew the axe. These tests share prefixes.

The repeat control reaches the page 16 rewind twice, on ticks
16,707 and 17,169. Across all paths the dry-area checker compared
27,183 visits to $961D and 3,969 advances at $9589 with the expected
object page and latch. It checked that each advance moved the cursor
two bytes and cleared the latch at $9594. The following states were
observed at $C08C and $C0CB, in cursor, page and latch order.

| Rewind | Before | After | Count |
| --- | --- | --- | ---: |
| 6 | 34, 6, 1 | 10, 2, 0 | 41 |
| 11 | 60, 11, 0 | 38, 7, 0 | 1 |
| 16 | 86, 16, 1 | 64, 12, 0 | 19 |

All 19 page 16 rewinds had 48 normal comparisons on page 15
after the marker. There were 46 at cursor 84 on object page 15
and two at cursor 86 on object page 16 in each window. None
covered the earlier-page branch. The separate CPU tests include
that case. The checker also paired slot zero's comparisons with
returns at $9588 across all 304 columns in these windows. Its
timer was $FF on every comparison. These windows share inputs
and do not establish either sufficient condition for all plays.

All 41 streams completed. All 693,689 frame comparisons matched
across 2 KiB of RAM. There were 121 active early returns and 53,465
tile entries. The fall control reached Y = 240 on frames 16,557 and
16,621 in movement state 2, away from the checkpoint.

The camera checker followed 64,892 active castle frames across
the 41 paths. All 64,766 gate calls saw the reset value and all
61 rewinds preserved the balance. Every path had maximum scroll
3, maximum remainder 31, maximum excess 39 and zero charged
exceptions. A synthetic control starts a batch after accumulating
31 pixels, serves three tasks at four pixels each and alternates
missing gates with secondary queue selections. It reaches excess
127 after 21 exceptions. The checker rejects the 22nd. These
artificial states test the accounting independently of reachability.

Before parser page 12 the trace checked 242,832 dispatches,
287 ordinary spawns, 123 group allocations and 288 plant allocations.
Slot 5 stayed clear. At that slot the filter rejected 11,604 reads
and admitted 26,610 row-14 reads. The counts include shared prefixes.

The turnaround slot trace starts at the first plant in the room
and stops at the first rewind or exit. Of 41 paths, 40 reached
the queued launch. Across 19,358 complete sweeps before a rewind
or exit, 774 reached the last dispatch with all five lower slots
occupied. There were 3,462 fish routine entries on slot 5.
The checker saw no occupied slot 5 in that window. These figures
count repeated prefixes and do not estimate the likelihood of
bypassing a checkpoint.

The checker reconstructs a traversal for each rewind. It checks
the order of slot visits in the last 80 columns, the decoder
entry offset, the flag after each call and the cursor advance at
the target. The reference path increments the flag twice on
column 51 and once on 52. It also increments 11 times over columns
122–126 and 12 times over columns 223–227 before taking pipes.

At the loop instruction itself all 61 checks rewound, including
41 on page 6, one on page 11 and 19 on page 16. On page 6 Y was
102 by the time of the check, three pixels above the pre-frame
position in the table. The traces test the collision and dispatch
assumptions on these paths only.

## Where the bounds come from

Distances are in pixels unless specified. The speed byte is the
signed high byte of a packed velocity. One unit of the speed byte
moves Mario 16 subpixels, or 1/16 pixel. Use floor division even
when moving left. The land cap is 40 and the swim cap is 24.

[CastleRuns](../Speedrun/CastleRuns.lean) applies [Dash](dash.md)
after translating the start position. After at least 32 moves
from rest, displacement in subpixels is bounded by 640 times the
number of moves less 10,704. A `Stretch` gives an upper bound per
tick. Lean proves that summing these bounds is exact in the
relaxation. The room models combine stretches using net distance
and permit jumps, enemy bounces and changes in vertical movement
whenever the horizontal bounds hold.

* **Loop.** Start at X = 40. Count the 1,024-pixel loop-back as
  continuous progress, giving a target of 1,300. In one branch
  allow packed speed up to 304 per elapsed tick, capped at speed
  byte 24 through tick 30. In the other require X below 61 on
  tick 26. From either point grant packed speed 6399 plus 456
  per further tick up to the running cap. Assume no additional
  net progress from the moving platform or other pushes.
* **Raised pipe.** From X = 1848 reaching X = 2419 from rest takes
  at least 246 ticks. After the fifth update, the [climb proof](#running-on-the-raised-pipe)
  tracks position, speed and facing together. Reaching the pipe
  takes at least 21 ticks from contact, including the Down input.
* **Axe.** From X = 4152 the right foot at X + 12 needs to reach
  4816. Even granting an empty room, after 277 moves the bound is
  X = 4802.6875. The model does not optimise the last necessary
  controller input.

### Drawing the raised pipe

The generated `GlobalRun.raisedFromMap` theorem supplies the same
267-tick minimum from CPU states reading the rendered level. It
links the column parser, support checks, side collisions and climb.
The [combined proof](../tools/raised-run.lean.in) takes this through
to both full-run clocks. In `GlobalRun.Mapped`, every raised-to-turn
transfer requires a traversal with these checks or a separately
charged alternative. Revisits have the same obligation. All other
transfers keep the uncapped parser and bypass rules.
`GlobalRun.mappedOptimal` proves both lower bounds and gives
witnesses for 17,865 frames to the axe and 17,844 to last input.
Run `uv run --no-project tools/prove_global.py ROM` after building.

The direct witness works for any choices of the five plant slots.
It takes 246 ticks to reach the wall at X = 2419 + 48/256, five
moves to reach X = 2418 + 240/256 and 16 more to enter the pipe.
For the last 16 moves the horizontal model uses six airborne
updates, then grounded movement. In QuickNES, replay HappyLee
through frame 16177, then hold B and Right for three frames,
add Down for one frame and finish with Down alone. Both calculations
finish at X = 2437 + 144/256. The timing witness uses an aligned
load and nine skips to reach camera 2308, cursor 166. These are
synthetic parser steps. The observations need not share a single
CPU history. The movement modes, approach to the foot checks
and small-player probe index remain assumptions.

[Floor.landing](../tools/raised-floor.lean.in) runs the ordinary
right-foot landing path from $DCF6 to $DD5E. The mapped proof
requires a successful run with the launch height read from the
result. An unsupported instruction, exhausted fuel or unexpected
branch cannot supply this evidence. Assume the small-player probe
index 14, no spring animation ($070E = 0), X = 2419–2423 and
Y = 96–100 or 112–116. Given the rendered cells, the path succeeds
exactly at X ≥ 2420 with a nonnegative vertical speed byte.
The tile classification returns X register 0 for tile 20 and
1 for tile 98. Both paths clear player state and $009F, $0433
and $0484, align Y to 96 or 112, and preserve horizontal position,
speed, facing, collision mask and the four monitored pipe cells.
The theorem allows arbitrary Down input.

Run `uv run tools/check_raised_floor.py ROM` to compare against
py65 with randomised RAM and registers (seed 56566). Vary all 256
vertical speed bytes, both airborne states, Down and the 50 pixel
pairs. Of 51,200 pipe cases, 10,240 missed both feet and each row
had 10,240 rising skips and 10,240 landings. At speeds 0, 127, 128
and 255, removing the pipe gave 800 misses. Filling the neighbour
gave 400 skips and 400 landings with the left tile taking priority.
These are isolated CPU fixtures.

As a negative control, changing the X fraction at $0400 in
`GlobalRun.Sample.cpu` from 48 to 49 while retaining the target
position caused Lean to reject `Sample.touch` at the wall response.
Restoring 48 passed the same check.

### Camera at the raised pipe

[Camera.visible](../tools/raised-camera.lean.in) bounds Mario's
integer X after the screen clamp by the camera origin plus 239.
The landing and the foot probes use the same X = 2419 + i before
the wall response. The camera must therefore have reached 2180.
With at most 21 parser exceptions the lag bound needs only 2176
to show that the cursor has passed column 152.

The projection checks the stored right edge against the result
of $B038. The right-edge subtraction at $F1F6 distinguishes a
negative high byte from a gap of 0–15. In the latter case the
table index selects $7F or $3F, forcing the right clamp. A
negative high byte selects $FF and the left clamp takes priority.
For larger safe gaps the model grants any flag byte. It checks
the response at $B005 in all cases. Assume pre-clamp X below
32768, the indicated subroutine calls and preservation of the
relevant bytes between the projected instruction blocks.

`GlobalRun.Approach` shares one dash between landing and the last
camera advance up to landing. The player slot at $F12A computes
the relative X copied by $EFC0 to $0755. Assume the sampled
player is at or ahead of the left edge and at most nine pixels
ahead of the corresponding dash sample. The projected calls
assume these coordinates and the saved byte persist where used.
At $AF93 allow the sum of $06FF and $03A1 modulo 256 to be
0–4 or 129–255. Lean checks the gates and the two-byte camera
write, deriving a saved offset of at least 80 and an advance of
at most four pixels. The example uses a three-pixel advance
from 2305 with saved offset 112.

Assume no rewind and at most four pixels of forward scroll per
tick over the five wall moves. At column 176 or later the camera
must have reached 2432. Even allowing 20 pixels since landing,
`Approach.late` and `raised_lower` give at least 268 ticks.
Thus `GlobalRun.raisedWork` needs the landing and five movement
checks only for columns 153 through 175. This first-pass argument
no longer needs a separate eight-tick travel estimate per
observation. The other pipe and rewind estimates above still
use the weaker opening.

Run `uv run tools/check_raised_camera.py ROM --rows` for the
isolated py65 fixtures. All 86,016 consistent cases matched.
Offsets 240–255 clamped to 239 and larger unsigned offsets
returned to zero in the full sweep at origin 2308. Extending
the right edge by one allowed offset 240. Independently,
changing the subtraction at $B035 from 16 to 15 in the local
proof input made the kernel reject `Camera.clampCode`.

In the replay check, 38 trials including both controls reached
X = 2419–2422 grounded at Y = 96 or 112 with Right masked.
All matching observations had camera origin 2308 and cursor 166.
The saved-speed check below also verifies the last advance on
four approaches and the edges and scroll bounds on all 83,224
observations. The edited suffixes share these four approaches.

[ColumnCPU](../Speedrun/ColumnCPU.lean) executes the instructions
used by the column renderer. It models A, X, Y, carry, negative,
zero, the program counter, a local stack and selected RAM bytes.
A read of absent data, unsupported instruction, or exhausted fuel
fails the calculation. Store each byte plus one so an unwritten
cell can be distinguished from a written zero. The stack models
balanced calls and the jump table's consumption of return addresses.
Assume sufficient stack space and no interference from interrupts.
There is no timing, device or DMA model in this calculation.

[The parser projection](../Speedrun/RaisedRender.lean) starts
at column 112 on page seven with the castle header settings,
no active objects and an initial skip of seven pages. It runs
$93FC then $92DB through their returns for each of 41 columns.
Between columns carry the 19 listed cursor and scenery bytes
and the last writes to eight monitored cells. Other scratch RAM
starts unspecified. Registers and flags start cleared. Assume this
projection, the dry area pointer $A3FC and the world and level
numbers. The plant scan can independently find the first free
slot at any of indices 0–4 or find all occupied at each of
columns 115, 122, 132, 142 and 152. Occupied flags use the
representative value 1. Other flags are omitted after the first
free slot. No flags are supplied for the other columns.

[The generator](../tools/raised_render.py) uses py65 to propose
the intermediate cursor and tile states. Lean checks each using
the local PRG and `decide +kernel`. The caller may choose different
slots at every pipe. `Renderer.layout` checks the final eight writes.

| Cell | Column | Row | Value |
| --- | ---: | ---: | ---: |
| $0617 | 151 | 4 | 0 |
| $0627 | 151 | 5 | 0 |
| $0637 | 151 | 6 | 0 |
| $0647 | 151 | 7 | 0 |
| $0618 | 152 | 4 | 16 |
| $0628 | 152 | 5 | 20 |
| $0638 | 152 | 6 | 20 |
| $0648 | 152 | 7 | 98 |

[History.stable](../Speedrun/RaisedCells.lean) permits arbitrary
scroll writes in columns 153–182, other edits elsewhere and
same-address restores of values saved since the draw. It excludes
stale block restores and unrelated edits to the monitored cells.
Column 183 aliases column 151. A rewind can reuse the same cells
earlier. Such a path needs a new history before the proof applies.

Run the following with the local World ROM and replay inputs.
The joint proof uses the same generator as the collision checks.

```sh
nice ionice -c 3 lake build
nice ionice -c 3 uv run tools/prove_global.py "$rom"
nice ionice -c 3 uv run tools/check_column_cpu.py "$rom"
nice ionice -c 3 uv run tools/check_raised_draw.py "$rom"
nice ionice -c 3 uv run tools/check_column_replay.py \
  "$core" "$rom" "$happy" "$maru" > /tmp/draw-replay.txt
```

The independent py65 trace comparison covered 66 column and slot
cases. All 63,388 instruction observations matched in PC, registers,
C/N/Z and local stack depth. The 5,332 writes changing projected
memory also matched. Initialising an unknown cell to zero counts
as a change. In a separate two-column test, vary all 64 occupancy
masks and three RAM and register patterns. Terrain 2 left both
neighbours empty in all 192 trials. Changing terrain to 5 at
column 151 filled both with 98 in all 192 controls. The pipe
survived in both cases.

QuickNES exposes pairs of columns per frame during area setup.
Compare the visible cursor states from 112 to 136, then each new
cursor through 153. From each movie at first control, replace
16 inputs with a fixed movement mask starting at offset 0, 40,
80 or 120. Test all 16 masks and keep the unedited control.
Observe 266 frames per trial. All 1,374 post-control cursor
observations on edited paths matched. Of 64 edits per movie,
24 HappyLee and 38 Maru edits reached cursor 153. All 6,330
frames from that point matched the eight cells. The controls added
34 cursor observations and 215 frames after drawing. Repeated
prefixes and consecutive frames are dependent observations.

### Running on the raised pipe

The earlier model assumed walking speed throughout the climb.
A controller edit in HappyLee’s climb breaks this assumption. Keep
the movie through tick 16 after contact on frame 16,161. Hold B
and Right for ticks 17–20, add Down on tick 20 and hold Down
alone on tick 21. Tick 19 advances **27 sixteenths** of a pixel
against the old limit of 24. On tick 20 Mario reaches X = 2435.9375
and misses the pipe by one sixteenth. The next tick enters it.
`CastleRuns.clip_ref` uses this trace for the climb.

[Raised.fiveModes](../Speedrun/RaisedModes.lean) supplies the
two starting bounds for [the climb](../Speedrun/Raised.lean) in
the mapped proof. Start at 2419 ≤ X < 2423 with packed speed
0–255 (256 units per speed byte). Allow ground skid resets,
coasting and both friction tables. At positive airborne speed
bytes 1–24 the mapped model derives walking friction. Byte zero
still allows running. The earlier [Raised.five](../Speedrun/RaisedWall.lean)
proof assumes air movement on moves four and five and on move
two after negative speed. The mapped proof drops the move-two
condition and allows a second way to justify moves four and five.

The key distinction is one pixel. At X = 2419 the side probe
can hit column 152, but both feet still sample column 151.
`shortFoot` runs the foot lookups from $DCF6 for Y = 96–100 or
112–116, assuming the neighbouring cells $0637 and $0647 are
empty. At that X an airborne approach reaches the side checks
still airborne. A landing in the assumed pre-push X range
2419–2423 therefore needs X ≥ 2420. With nonnegative speed,
`bodyHit` and `touchBounds` give the one-pixel push, masked Right
and stopped speed byte. The older `Touch` test only excludes a
specific miss. The mapped proof above supplies it from a successful
landing and reuses the facing byte from the foot check.

The generated `raisedFromTile` theorem derives the wall call from
the first right-side probe. [Ascent.height](../Speedrun/RaisedAscent.lean)
starts at Y = 96 or 112 with ordinary jump speed or zero. Each move
adds the current velocity to position before applying gravity.
Allow 30–144 units of downward acceleration while rising, 0–144
otherwise. On tick five the fastest allowed rise leaves at least
96 × 256 − 5 × 1280 + 10 × 30 = 18,476 position units. Thus
integer Y is still at least 72. With zero gravity Y could reach
71 and the probe could miss.

For X = 2419–2423 and Y = 72–119, `siteHit` executes the probe
at $E3EC and follows the returned tile from $DD76 to the call
at $DDFF. It checks all 480 pixel and state combinations. Assume
small Mario has reached probe 19 with side 1, player state 1
or 2 and an intact pipe (16 at $0618 and 20 at $0628 and $0638).
The lookup moves from lip to body at Y = 88. The subroutine
at $DFB0 must return X = 0 for the indexed tile classification.
`wallReads` proves that only seven RAM bytes matter for the
projected outputs of $DF4B. This lets Lean check the wall
response without expanding the probe's scratch writes again.

[Left.probes](../tools/raised-left.lean.in) follows $DD5E through
both left probes to the first right call at $DD73. The renderer
supplies empty cells $0617, $0627 and $0637. The foot proof
preserves those cells and probe index 14. For all 240 pairs of
X = 2419–2423 and Y = 72–119, with arbitrary player state and
initial X register, the side byte becomes 1 and Y register 19.
`GlobalRun.viaLeft_eq` forwards the projected player, tile and
collision bytes to the right probe. The projection discards
scratch writes and temporary flags. Changing $0627 from 0 to 98
in a temporary copy of `Left.vacant` made the kernel reject
`Left.probes` at X = 2419, Y = 88.

Below X = 2419 assume free motion. A wall push masks Right for
the next move. A skid can invalidate the earlier move-two bound
if air movement is optional. In `skidExample`, speed changes
from 0 to −456 to 456. The first move loses two sixteenths of a
pixel and the next recovers one. This example is in the relaxation.
In general, if move two ends above 255 it must finish at most
one sixteenth short of the wall. Another positive speed byte
would meet the wall. Thus move three ends at speed ≤ 711 even
with the skid reset.

The [mapped proof](../tools/raised-link.lean.in) carries two RAM
bytes across all five moves. Allow arbitrary saved magnitude
($0700) and moving direction ($45) at contact. A coast retains
both. On an airborne coast, check the neutral branch at $B3AC.
On a friction call, [Saved.update](../tools/raised-saved.lean.in)
runs $B5CC. Both paths run horizontal movement at $BF09 then
the direction routine at $B141. The resulting X coordinate feeds
the wall test. With no spring animation and X in 2048–16775183
subpixels, Lean derives a displacement of 16 times the signed
speed byte, including fractional carry and borrow. This interval
excludes 24-bit wrap for every possible speed byte. Whenever the
packed output speed is at least 256, the saved magnitude equals
its integer speed byte and direction is 1. A wall hit can leave
the old magnitude in RAM, but the resulting speed is at most
255. Thus a stale running magnitude cannot affect a selector
call at positive speed bytes 1–24.

The [selector](../tools/raised-turns.lean.in) at $B51C supplies
the adder. Ground code at $B35D updates facing from the command
before friction masks it. Run $B5CC with the same adder, command
and mask. Assume ordinary land limits, an unchanged speed or a
ground skid reset at friction entry, and the stated correspondence
of projected CPU calls. The proof excludes unrelated writes
to the two saved bytes between updates.
The previous airborne alternative and its independent speed
assumptions are unnecessary for the mapped proof.

Run `uv run --no-project tools/check_raised_saved.py CORE ROM HAPPY.fm2 MARU.fm2`
to check the four wall contacts at heights 96 and 112. For each,
use the original suffix, all 64 held A/B and directional settings
and all 4,096 two-input prefixes followed by three seeded inputs
(seed 1792). These trials share prefixes. All 11,262 observations
with speed at least 256 matched the invariant. Another 7,194 of
the 83,224 observations had speed byte zero and nonzero saved
magnitude. HappyLee's reference holds 38 through two coasts,
then records 2, 4 and 6. The Lean witness uses the same values.
Replacing 2 with 25 in that witness caused rejection at both the
third move's output and the fourth move's selector input. All
16,644 five-move schedules met the release bounds below.

Starting facing right permits at most 228 extra units. Otherwise
an increment above 416 requires ending facing right and cannot
exceed 456. The fourth move thus reaches at most 1167 when facing right
and 1127 otherwise. At the fifth move the bounds are

* X < 2419 with speed ≤ 1543, or ≤ 1583 when facing right.
* X < 2423 with speed ≤ 255 after a further collision or retreat.

The extra 40 units fit the same 15-move displacement bound
because facing right limits the next acceleration. The 267-tick
witness uses the ROM checks with two increments of 416.
`Sample.groundExample` checks a separate pair of moves in the
relaxation. From 711, walking friction gives 1127 and a ground
turn adds 456 to reach 1583. This tests the new branch without
claiming the starting state is reachable from power-on.

Run `uv run tools/check_raised_turns.py ROM` to repeat 153,600
py65 fixtures (seed 46364). At speed byte 4, the gains 228,
416 and 456 attained their respective limits in 600, 12,000
and 1,800 cases. With all other inputs held fixed, changing
the saved magnitude from 24 to 25 in the air increased the
gain from 416 to 456 while retaining face 2. This violates
the 416 limit in isolation. The five-move invariant rules out
this pairing for a positive speed byte below 25.
At speed byte zero a masked Right command on the ground changed
face 2 to 1 with zero gain. The fixtures skip intervening animation
and do not establish which states are reachable in play.

The py65 test starts earlier at $DD5E. It checks both probe
directions, the returned tile and zero flag, X register, wall
call and horizontal response. Vary X = 2418–2423, Y = 71–119,
signed speed −40 to 40, player state 1 or 2, and pipe present or
absent. All 95,256 cases matched, including 38,880 hits.

A second test starts at $DCF6 with a nonnegative horizontal
speed byte from 0 to 40, each facing from 0 to 3, the five
pre-push X positions and both five-pixel landing bands. Repeat
with the neighbouring floor cell occupied. All 16,400 cases
matched. Of 14,760 landings, 1,640 were at X = 2419 before
the push. Every one of those required the extra floor cell.
This is a counterexample to omitting the empty-cell assumption.

`Raised.of_rule` bounds each next velocity and displacement from
the ordinary acceleration rule with its opening-only conditions
disabled. This permits switching to running on landing. At an
entry on tick 20, the bound uses grounded braking or an airborne
approach below running speed. Earlier candidate entries need
no last-input restriction.

Lean checks the finite table in `Raised.frontier` by covering
both next facings from every row. Each row keeps its displacement
and speed together. At tick 19, the two right-facing bounds
are 245 sixteenths with speed 7083 and 246 with speed 7051.
Taking both maxima independently would allow 246 + 27 = 273
sixteenths. The joint bound on tick 20 is **272**. Measured from
strictly below X = 2419 this is short of X = 2436. The reset
branch starts with four pixels already charged to the same table.

### Can Mario land at running speed on tick 20?

[`Raised.finish`](../Speedrun/RaisedLanding.lean) derives the final
speed condition. Count moves from the wall contact. At tick 16,
the frontier bounds packed velocity by 6159. An uninterrupted
airborne sequence starting below 6400 cannot reach 6400. To
enter on tick 20 from the air with running speed therefore needs
a fast ground move on tick 17, 18 or 19 followed by a departure.

* A jump starts at −1024 or −1280 and can gain at most 144
  vertical velocity units per move. Even after three moves it
  is still rising. The ROM branch at $DD22 skips landing while
  the vertical speed byte is negative.
* A walk-off without upward movement must start at Y = 64 to
  land at the lip. Ground positions are assumed aligned to
  16 pixels, no higher than the lip. In the last three moves
  Mario cannot gain more than 7.5 horizontal pixels. Even for
  a final X of 2428, every possible fast departure is at
  2420 ≤ X < 2436. The small player's right foot at X + 12
  reads column 152. The ROM lookup at $E3E8 gives cell $0618
  throughout this interval. A left pipe lip there precludes
  an empty right foot.

If the final move instead uses grounded movement, the input
routine at $B0E9 clears both direction bytes for Down combined
with horizontal input. The pipe test at $DEE8 requires Down
to survive. Grounded entry therefore has zero horizontal input
and at high speed loses at least 152 packed units to braking.

The generated `ScreenCode.PipeTile.raisedEntry` theorem supplies
the 267-tick clip charge. `Raised.of_frames` supplies the
acceleration rules from ordinary frame updates. Coverage still
requires the initial wall and fifth-tick conditions, horizontal
motion and launch flags, and the link between each segment and
the same play. For a fast late departure followed by entry we
assume either an ordinary unimpeded jump with the final speed
tested by the game, or a walk-off with the stated alignment,
no upward impulse and a missing right foot at lip height.
This assumes the lip cell persists and the floor dispatcher
would support a grounded player there. A head collision,
external impulse or altered tile history needs separate treatment.

The py65 test runs input preparation and the two-foot floor
dispatcher on 2,592 combinations of X = 2419–2445, present or
absent lips, three vertical speeds, two initial movement states
and eight direction masks. The 832 supported cases include
90 pipe entries. The intervening movement is supplied by the test.

### Turnaround

[CastleTurn](../Speedrun/CastleTurn.lean) charges the distance needed
to change the pipe destination and then return to X below 3405.
From X = 3128 the airborne case must reach 3457. Split the residual
packed speed on the last nonnegative move into two ranges. Give
each range its most favourable upper endpoint for braking and lower
endpoint for accelerating left.

| Residual speed | Outbound minimum | Return minimum |
| --- | ---: | ---: |
| 0–255 | 162 | 33 |
| 256–415 | 161 | 34 |

`uncoupled` constructs a spurious 194-tick path by allowing both
advantages together. The coupled projection excludes it.

The exact movement envelopes are the functions `braking` and
`back`. They assume walking friction across the reversal, including
15 return moves with gains at most 416, then allow 456 with a
cumulative penalty of 380 by return move 17 for changing facing.
The ground-skid case permits X = 3456, a skid from speed byte at
most 10, six moves between the pre-skid and post-skid checkpoints,
then a slower start with walking speed through return move 17.
Both checkpoints must reach 3456. The 17 approach and 27 return
bounds are `skid` and `fromRest`. These are assumed inequalities
on movement, not consequences proved from the collision engine.
A different landing, turnaround or way to advance the parser
could fall outside them.

### Swim

[Swim](../Speedrun/Swim.lean) starts at X = 56. Require at most
304 packed speed on the first move. Subsequent gains can be 152
when facing right and 304 otherwise, always permitting small
results up to 608. A non-right facing result from a speed below
byte 11 must be at most 456. These relaxed skid constraints bound
the advantage of using both horizontal directions. Lean proves
that the first 29 moves reach at most X = 75.8125. Even granting
full swim speed thereafter gives at most 1074.8125 on tick 695.
The side pipe requires X at least 1075.

## Replay tests

Use the [pinned NTSC setup](../tools/README.md). Keep the individual
observations and generated openings locally.

```sh
nice ionice -c 3 lake build --quiet
nice ionice -c 3 uv run --no-project tools/check_castle.py \
  "$core" "$rom" "$happy" "$maru" /tmp/castle-open.txt > /tmp/castle.txt
nice ionice -c 3 lake env lean --run tools/castle.lean /tmp/castle-open.txt
nice ionice -c 3 uv run --no-project tools/contact_sweep.py \
  "$core" "$rom" "$happy" "$maru" > /tmp/contact.txt
```

Pair the two movies by room and seed. Each restore control must
reproduce the power-on projection. Seeds 0–31 replace all 40
opening inputs with generated movement masks. Including originals,
the Lean checker accepted 13,200 updates. Seeds 32–63 replace one
to four inputs starting in the last 60 movement ticks. Allow 24
extra frames to reach the next control or axe. Check destination
by position and control state after the expected transfer. Other
transfer lengths are outside this test.

| Movie | Loop | Raised pipe | Turnaround | Swim | Axe |
| --- | ---: | ---: | ---: | ---: | ---: |
| HappyLee | 12 | 10 | 3 | 17 | 14 |
| Maru | 11 | 11 | 5 | 11 | 17 |

Each cell counts successful exits out of 33 including the control.
All 111 passed the projected checks. The other 219 missed the
criteria. Branches share prefixes. No independence or coverage
of arbitrary inputs is implied.

An initial raised-pipe projection required contact below X = 2419.75.
For each movie, replace each of 26 inputs through the observed
contact with each of 16 movement masks, including unchanged inputs.
Of 832 trials, 36 had a stationary ground contact outside the old
band. Replays showed deeper entries being pushed back again.
That led to a check of the wall edge four updates later.
All 198 trials entering the raised pipe within 30 ticks of the
original contact passed this edge check. Six late contacts on
tick 273 failed it and did not enter. This sweep detects pipe
entry only. All 198 entries also passed the fifth-tick and mixed
speed checks. The paired room tests above check the destination.

For post-contact edits use the same arguments as the contact sweep.

```sh
nice ionice -c 3 uv run --no-project tools/clip_sweep.py \
  "$core" "$rom" "$happy" "$maru" > /tmp/held.txt
nice ionice -c 3 uv run --no-project tools/clip_sweep.py \
  "$core" "$rom" "$happy" "$maru" --final --steps /tmp/clip-steps.txt > /tmp/final-masks.txt
nice ionice -c 3 lake env lean --run tools/clip-check.lean /tmp/clip-steps.txt
nice ionice -c 3 uv run --no-project tools/clip_sweep.py \
  "$core" "$rom" "$happy" "$maru" --approach > /tmp/approach.txt
nice ionice -c 3 uv run --no-project tools/clip_sweep.py \
  "$core" "$rom" "$happy" "$maru" --first --steps /tmp/first-steps.txt > /tmp/first.txt
nice ionice -c 3 lake env lean --run tools/clip-first.lean /tmp/first-steps.txt
nice ionice -c 3 uv run --no-project tools/clip_sweep.py \
  "$core" "$rom" "$happy" "$maru" --first --lower \
  --steps /tmp/lower-steps.txt > /tmp/lower.txt
nice ionice -c 3 lake env lean --run tools/clip-first.lean /tmp/lower-steps.txt
```

In the first check, start holding any of 16 movement masks on
ticks 1–20, add Down on tick 20 and then hold Down alone for
three ticks. Include the two unchanged climbs as controls.
Of 642 trials, 254 entered. All passed the new checks. Six
HappyLee and 26 Maru entries exceeded the previous walking bound.

The second check keeps each movie through tick 16 and exhausts
all 16⁴ sequences of A, B, Left and Right on ticks 17–20, adding
Down on tick 20. Neither prefix yielded a tick-20 entry. In
576 HappyLee trials Mario reached X ≥ 2436 while airborne.
All 576 were rising. Of these, 384 jumped on tick 18, 160 on
tick 19 and 32 on tick 20. The closest grounded gaps were 1/16 pixel for HappyLee and 9/16
for Maru. These results apply only to the fixed prefixes and
button sets. The logs give every input and outcome.

The Lean checker replays each distinct horizontal transition on
ticks 6–20 from its observed initial state, saved pad and previous
A/B bits. All 16,678 distinct transitions matched, including
fractional speed, facing and the run timer. The 1,966,080
observations include repeated prefixes. Changing one output
subpixel, one packed velocity unit or the facing direction
in the first row caused the checker to reject it.

The third check uses the B and Right edit from the near miss
on each reference. Replace any single movement mask from 69 ticks
before the original contact through tick 20 afterwards, retaining
Down on tick 20. None of the 2,880 trials entered the raised pipe
by that deadline. In 82 trials Mario ended grounded at or beyond
X = 2436. All 82 were on the lower floor at Y = 176.

At the reference contact tick, 2,357 trials had 2418 ≤ X < 2423
with Right masked. All 140 with X < 2419 were airborne. Among
the grounded trials, 2,101 were at Y = 96 and 24 at Y = 112.
The last seven columns record Y, player state, collision mask,
$0637, $0638, $0647 and $0648. All 2,357 had tile bytes 0, 20,
0 and 98. These are observations on the reference tick,
which may differ from the first contact tick on edited paths.

The fourth check exhausts all 16⁵ sequences of A, B, Left and
Right starting at each reference contact. The two movies supply
only the starting states. HappyLee starts at X = 2419 + 48/256
with speed 248, Maru at X = 2419 + 80/256 with speed 168. Both
have Y = 96 and Right masked. All 2,097,152 sequences met the move-two
and move-five bounds. Each prefix is executed once per root,
giving 2,236,960 transitions. The checker matches the 35,872
distinct records against the observed friction limits and adder,
the allowed base speeds, masked input, displacement and wall
response. It also checks all three pipe cells, the vertical position
update (including launch fraction reset) and the velocity change.
Observed integer Y ranges on moves 1–5 were 91–96, 86–96,
81–97, 76–98 and 72–100. Increasing the first row's output X,
speed, collision mask, friction adder, Y fraction or any
tile by one independently caused rejection. So did decreasing
the vertical velocity by one.

The fifth check (`--first --lower`) releases all buttons for
one tick ten ticks before each contact. Mario lands at Y = 112
with the same horizontal position and speed as the corresponding
reference. The initial Y fractions change from 224 to 200 for
HappyLee and 16 to 80 for Maru. A further 2,097,152 sequences
met the bounds. All 35,872 distinct records matched across
2,236,960 transitions. Integer Y ranges were 107–112, 102–112,
97–113, 92–114 and 88–116.

The initial model incorrectly required walking friction at speed
byte zero. On tick five at X = 2418.1875 with packed speed 248,
Right alone can still add 456 to reach 704. The endpoint checks
alone missed this discrepancy. Repeating the sweep with transition
logging produced identical endpoint logs. Checking all 2 KiB
of RAM on every restore reproduced both logs. The checker infers
air movement from the prior state and A button edge. No tree
reaches Y = 71, where the side probe can miss. These checks omit
Up, Down, Start and Select and do not prove that all earlier
approaches lead to these four contact states.
