# Last necessary input in the NTSC movement model

[`FirstHop.optimal`](../Speedrun/FirstHop.lean) proves a minimum
last active frame of **17,844** using the [axe model](world84.md)
and additional ending assumptions. QuickNES counts from one, after
skipping two initial neutral FM2 rows. The corresponding FM2 input
row is 17,846. These are different clocks from the axe comparison.

| Movie | Last active QuickNES frame | Last active FM2 row | Axe frame |
| --- | ---: | ---: | ---: |
| HappyLee | 17,847 | 17,849 | 17,865 |
| [N1](../tools/README.md#full-game-timing-control) | 17,844 | 17,846 | 17,866 |

N1 is an existing candidate from the prior investigation. This
result makes no claim about publication or obsoletion rules.

## Why only one earlier input needs a collision argument

[Coast](../Speedrun/Coast.lean) starts the final jump at Y = 128,
with both fractional bytes cleared. It integrates packed Y and
velocity in units of 1/256 pixel. The three distinct land profiles
use initial velocities −4, −4 and −5 pixels per update, rising
forces 32, 30 and 40 and falling forces 112, 96 and 144. Releasing
A switches to falling force. The velocity clamp tests the fractional
byte after the update.

Assume an uninterrupted jump and a foot contact in the axe row,
96 ≤ Y < 112. The last active frame must be at least as late as
the end of the initial A hold. The model even allows the hit on
the way up. Lean checks holds 1 through 35 for each profile and
proves all longer holds give the same vertical trajectory as 35.
Once the trajectory descends past the axe row, it cannot return.

The maximum coast is 22 ticks. Equality requires the fast profile,
22 ticks of A and axe contact on jump tick 44. Since the earliest
axe is 17,865, the only remaining way to beat N1 in this model is
to release after frame 17,843 and hit the axe on 17,865.
[`without_guard`](../Speedrun/LastInput.lean) checks that the
movement projection alone admits precisely that combination.

## The critical collision

On that schedule the first jump update is frame 17,822. At frame
17,831, ten updates into the jump, Mario is at Y = 85. Reaching
X = 4804 in the remaining 34 ticks requires X ≥ 4719. The dash
bound after 244 ticks from X = 4152 gives X ≤ 4720.1875.
The small player's collision box extends from X + 3 to X + 13 and
Y + 20 to Y + 32. [LastInput](../Speedrun/LastInput.lean) excludes
survival for a live front enemy box with origin anywhere in
[4707, 4732] × [84, 115] and offsets [0, 16] × [2, 21].

[FirstHop](../Speedrun/FirstHop.lean) derives a tighter position
under the following assumptions for the earliest schedule.

* The last room starts on frame 17,587. The screen reaches the
  spawn threshold when Mario first reaches X = 4529, using a lead
  of 112 pixels. There is no extra parser delay. The dash bound
  excludes tick 167 or earlier. The remaining distance to the axe
  forces the crossing by tick 168.
* The front enemy occupies slot 1. The first range draw uses the
  second random byte four updates after spawn. The random register
  starts with high bytes A5 00 at frame 3 and skips exactly 19
  updates through the draw. [Draw](../Speedrun/Draw.lean) proves
  that 17,737 shifts give byte 198. The two low bits select range
  17. Only the first two bytes feed the register's feedback taps.
* The first hop proceeds uninterrupted, moving horizontally every
  fourth frame. The model starts at (4720, 128) with horizontal
  step +2 and reverses to −1 at the range limit. On update 31
  the enemy rises one pixel and launches at −2 with gravity 15.
  For every initial fractional Y byte, after 76 updates the origin
  is (4728, 95) or (4728, 96). Assume an active lethal collision
  check with no invulnerability or prior enemy defeat.

The corrected [castle page latch](world84.md#which-pipes-can-win)
places the front enemy at stream offset 53. The ROM theorem
`frontRecord` checks the slot 1 comparison at X = 4720 starting
from offset 53, page 18 and a clear latch. This is conditional on
reaching that parser state and on the choice of slot.

The [allocation proof](../tools/front-spawn.lean.in) derives the
index used for the random lookup. With the same 112-pixel lead,
[Front.windows](../Speedrun/Front.lean) puts the first crossing
for record 51 at tick 155 or 156 and record 53 at tick 168.
Both earlier timings have witnesses in the dash relaxation.
The right edges at those crossings lie in 4640–4643 and 4672–4673.
For every such edge, Lean executes the ROM from $C0CC up to the
call at $C20E. It checks ID 21 at (4688, 176) and ID 45 at
(4720, 128). Initialisation can move the flame immediately.

The proof assumes ascending visits, the stated cursor, page and
latch at each crossing, no loop or queued enemy, and an eligible
task at each required free visit. Each slot has a separate snapshot
so intervening AI calls can change RAM.

[VacancyCode](../tools/vacancy.lean.in) derives the two vacancies.
At tick 116 assume each slot is empty or still holds its original
plant at X = 4152 or 4264. The dash and deadline give camera origin
4287 or 4288. For both positions the ROM calls $C998 to erase either
plant. Before the first crossing the pending record at X = 4688
is beyond the 48-pixel lookahead. Allow skipped visits or the idle
fallback at $C216 with no vine or active frenzy. This leaves both
slots free for the first crossing.

The first flame turns on the frenzy at $06CB. Subsequent out-of-range
visits can now write ID 21 even to an empty slot. The important byte
is the live flag. The following facts keep slot 1 free.

* The area clear at $90CC resets slot 5. The loop at $8FE9 clears
  the timer at $078F. Screen setup can overwrite the front index
  at $0368. The later loop at $9077 clears it again. Assume the
  index stays unchanged from this second clear to the first flame.
  The [store history](#which-writes-can-change-the-flame-timer)
  keeps the timer zero until the first flame.
* At $C5A3 the ROM checks the indexed ID. Slot 0 now contains ID 21,
  so the branch for an existing Bowser fails. All eight delay table
  indices and both difficulties give delays of 80, 96, 207 or 223.
* Allow at most one timer service per tick under the store rules.
  The gap is at most 13 ticks. With record 53 out of range,
  the frenzy fallback writes ID 21 but returns without setting the
  flag. On the threshold tick the record takes priority.

The projection supplies the pending records and their initialisation
dispatch, the timer service bound and the absence of other slot writes.
It checks the lookahead inequality on every projected wait. It does
not execute every parser instruction on these waits.

The [timer sweep](../tools/check_frenzy_slot.py) gives a counterexample
if the reset condition is dropped. With slot 0 receiving the first
flame at camera origin 4385 and 13 ticks until Bowser, initial timers
1–12 put a second flame in slot 1 at expiry. Initial zero or 13–255
give slot 1 to Bowser. These are synthetic states. The 512 isolated
probes at origins 4416 and 4417 confirm the priority change for every
timer byte. Eight plant checks, 16 delay loads and a control with an
existing Bowser exercise the other branches.

[FlameCode.retained](../tools/flame.lean.in) proves that the flame
keeps slot 0 for up to 32 updates while the right edge stays in
4624–4678. The timer at $078F matters. A nonzero timer retains
X = 4688. With a clear timer and no earlier Bowser the position
setup places the flame at X = 4672–4675. Each update can freeze
or move the flame left by at most two integer pixels. The proof
allows arbitrary difficulty, freeze and fractional X bytes at each
update. It checks the flame is at least 73 pixels ahead of Mario
after each horizontal update and executes the offscreen test at
$D67A through the branch to the return instruction.

`FrontCode.tracked` derives the camera bounds from the dash and
axe deadline. The crossings are 12 or 13 ticks apart. Slot 0 is
inspected before updating it, leaving 11 or 12 intervening updates.
The dispatcher therefore skips slot 0 and selects slot 1.
This assumes the projected trace describes the slot visits.
The proof skips sound, random Y setup, vertical movement, graphics
and collision calls. It assumes these and other slots preserve
the relevant flag, ID and horizontal position. It does not derive
the full call sequence or exclusion of other writes after setup.

The [py65 test](../tools/check_flame.py) runs the parser and 13
isolated slot updates for 384 combinations of initial camera
position, random byte, difficulty, timer, freeze and camera speed.
All retained the flame. Lean holds camera origin 4385 fixed and
py65 holds flame X = 4672 fixed. Both check the removal call at
relative X = −73 and 328 and retention at −72 and 327. The test excludes player contact, other slots and
timer service.

`GlobalRun.allocatedInputOptimal` joins this to the route bound.
`FrontCode.equivalent` checks that hiding the snapshots gives
exactly the previous scene predicate. The witness uses synthetic
slot states. The later collision still assumes a live slot 1 and
the clock and uninterrupted hop conditions still apply.

Run the isolated tests with

```sh
nice ionice -c 3 uv run tools/check_frenzy_slot.py "$rom"
nice ionice -c 3 uv run tools/check_flame.py "$rom"
nice ionice -c 3 uv run tools/check_front_spawn.py "$rom"
```

With fixed occupied slots the last test checks 9,792 isolated
parser calls and 4,096 six-slot passes. In 140 synthetic passes Bowser took the
only free slot and the rear search continued to index 6, where the
fixture leaves $15 zero. No pass with two or more free slots did
this. The test leaves reachability of the overflow open.

The [QuickNES test](../tools/check_castle.py) records the first
active enemy of type 45 and the preceding changes of cursor,
page and latch. The two unedited endings and 64 late edits showed
the sequence (49,17,0), (51,18,1), (53,18,0), (55,19,1). All
spawned at X = 4720 in slot 1 on tick 168 for HappyLee and 172
for Maru. Those edits start after the spawn, so they give only
two distinct approaches.

For an exploratory check from each room-entry state the harness
also replaces the entire input suffix. None of the 64 random
40-frame openings followed by 250 running frames reached the
spawn. Neither did 64 trials with one jump, or 64 more with two
jumps separated by 20–51 running frames. Extending that gap to
52–83 produced nine spawns in 64 trials. All occurred on tick
194 in slot 1 at X = 4720. With zero-based seed 4, both starting
states reached the spawn. Maru seeds 25–31 also reached it.
The test retains all outcomes and requires the seed 4 controls
to reach the record. These probes do not establish the slot or
timing for every possible earliest approach.

For each spawn the preceding frame showed the required slot free.
Slots 0 and 1 first emptied on ticks 69 and 114 for HappyLee, 72
and 116 for Maru, and 95 and 140 for the nine generated successes.
The tick 116 removal bound applies only to the earliest schedule.
All these approaches showed zero timer before the first flame and
a fresh delay of 207, decreasing by one per tick through Bowser.
ID 21 stayed live in slot 0 at every frame boundary through
Bowser's appearance. The gap was 13 ticks for HappyLee, 14 for
Maru and 11 for all nine generated successes. Only the earliest
schedule has the 12–13 tick bound. Frame boundaries cannot rule
out changes within a frame.

Delaying the final room one tick changes the random byte to 99,
selecting range 49. The measured origin 76 updates after spawn
is then (4758, 95). The theorem only needs the collision condition
on the earliest axe schedule. Its N1 witness grants one extra
elapsed frame in 8-4 and uses the 22-tick hold. Projection witnesses
do not establish input reachability. Replay supplies separate
evidence for the candidate.

These hypotheses still need coverage proofs. In particular, a
different way to launch or bounce into the axe, a change in slot
allocation or the random clock, a nonstandard camera lead or a
way to bypass the collision could invalidate the argument.
The code paths used for the projection are `InitJS`, `JumpSwimSub`,
`ImposeGravity`, `RotPRandomBit`, `BowserControl` and
`PlayerEnemyCollision` in the [annotated disassembly](https://www.6502disassembly.com/nes-smb/SuperMarioBros.html).

## Why the earliest schedule selects range 17

The ROM version of the last-input theorem replaces the fixed count
of 19 missed updates with a [clock model](../Speedrun/DrawClock.lean).
Starting on frame 3, each frame can advance both clocks, rotate
the random register alone, or advance neither. The interval timer
counts down modulo 21. Assume initial phase 0 and random word A5 00.

There are now two ways to account for time through 8-4 control.
The [interval proof](../Speedrun/LegClock.lean) assumes that after
removing frames that only rotate the register, the enabled ticks
and missed rotations can be allocated to the following intervals.
Each must still pay for its projected movement, flag and card
rules. Each charged load needs a separate masked edge.
The [screen model](intro.md) derives the boot row and the card
rule. Lean proves that **every tie**
in this projection has exactly the counts below. The phases follow
from the enabled ticks.

| Interval ending at | Enabled ticks | Missed rotations | End phase |
| --- | ---: | ---: | ---: |
| 1-1 control | 188 | 3 | 1 |
| 1-2 load | 1,746 | 2 | 19 |
| 4-1 control | 2,034 | 3 | 1 |
| 4-2 load | 2,061 | 0 | 19 |
| 8-1 control | 1,887 | 4 | 1 |
| 8-2 control | 3,045 | 1 | 1 |
| 8-3 control | 2,142 | 1 | 1 |
| 8-4 control | 2,100 | 1 | 1 |

The surface alternative in 1-1 can avoid both pipe loads. It
takes more than 1,748 enabled ticks even with a free castle walk.
For the other intervals, the [route rules](warps.md) allow extra
delays. The warp cards still need three and four masked loads.
Runs that bypass loads must justify a different projection.
The accounting only constrains totals, so a witness need not
reproduce the order of individual missed edges inside an interval.

The pooled alternative still allows runs without these cuts.
Assume phase 1 at 8-4 control and that the route fits its budget
after removing frames that only rotate the register and counting
at most 35 missed rotations. The route minimum requires 15,218
frames after frame 3. At equality, 15,218 − m enabled ticks take
the timer from phase 0 to phase 1. Only m = 15 works between 0
and 35. The cap matters because m = 36 would also give phase 1.

In the castle, charge enabled ticks plus one missed rotation
per transfer, with a separate masked edge for each. Assume the
room bounds hold on that budget, including the final 278 active
ticks. The draw comes four active ticks after spawn. At the axe
deadline of 17,865 there is no spare time. Both alternatives give
15,203 enabled ticks before the castle. Another 2,362 through the
four transfers and 172 in the final room give 17,737 rotations
through the draw. Proving that every cartridge run admits one of
the two projections remains open.

The [ROM template](../tools/random-clock.lean.in) checks that
$8034 writes A5 and preserves the next byte, whose initial zero
is assumed. It executes the loop at $811B symbolically for arbitrary
RAM and proves the two-byte recurrence. With X = 1, the code at
$D0DE reads byte 198 on this schedule and writes 17 to $06DC.
Lean checks the table for every byte and constructs a schedule
attaining 17 in the projection. The py65 cross-check covers all
65,536 leading words with one five-byte suffix per word and all
256 selector inputs.

## Collision check from the supplied ROM

[The local ROM check](world84.md#local-code-and-replay-checks)
also generates `Critical.optimal` from the
[collision template](../tools/final-collision.lean.in). This gives
the same global last-input minimum with a different survival test.
It permits either parity of the game counter on frame 17,831.
Assume the counter increments once by the next movement update.
The low bit is zero on exactly one of these two checks, even on
byte wrap. On the only jump capable of beating N1, the predictions
for that check are as follows.

| Frame | Mario X | Mario Y | Enemy X | Enemy Y |
| --- | ---: | ---: | ---: | ---: |
| 17,831 | 4719–4720 | 85 | 4728 | 95–96 |
| 17,832 | 4721–4722 | 81 | 4728 | 95–96 |

The proof applies the first-hop assumptions to the selected tick.
The enemy still takes 19 horizontal steps. Its vertical position
before adding the inherited fraction is 24,322 or 24,485 in units
of 1/256 pixel. Mario's horizontal bounds use the dash limit and
the remaining 34 or 33 updates at full speed.

Lean executes the box builder at $E29C with player shape 1 and
enemy shape 10. Assume a common camera origin, Mario on screen
and enemy X at most 239 relative to the camera. Neither box
wraps or needs clipping. The proof follows both axes of $E325,
passing RAM and Y through the axis change at $E37E. At the
comparison boundaries it supplies the expected X indices 0 and 1.
Both axes overlap for every position in the table.

The caller checks at $D853 and the injury path at $D874 are
separate instruction fragments. The proof assumes normal calls
with slot 1 selected, stable relevant RAM, the player in gameplay
state 8 and on vertical page 1, and the player offscreen byte below
240. The enemy must have ID 45, state zero, and zero offscreen and
prior collision bytes. Assume small-player status, no star or
injury protection, and that entering death precludes this finish.
Under these conditions the ROM sets the contact byte and writes
11 to $0E. This replaces the geometric survival premise for the
critical jump. The fragment boundaries, availability of the
collision check, first-hop prediction and coverage of all possible
jump types still need justification for arbitrary cartridge play.

The py65 check runs the box builder and continuous caller with
real subroutine calls. All 3,720 combinations of horizontal gap
6–9, fitting screen origin, player height 81 or 85 and enemy
height 95 or 96 entered death. Negative controls change the
counter parity, star, injury, prior contact, visibility or enemy
state, or separate the boxes along one axis.

## Reproduction

Use the [pinned movies and QuickNES setup](../tools/README.md).

```sh
nice ionice -c 3 lake build --quiet
nice ionice -c 3 uv run --no-project tools/check_coast.py \
  "$core" "$rom" "$happy" "$n1" /tmp/coast-open.txt /tmp/hop-enemy.txt \
  > /tmp/coast.txt
nice ionice -c 3 lake env lean --run tools/coast.lean /tmp/coast-open.txt
nice ionice -c 3 lake env lean --run tools/first_hop.lean /tmp/hop-enemy.txt
```

Both movies reached the expected axe frame after replacing the
suffix with neutral input. Removing the last active input from
either failed to reach the axe within 180 more frames. Both
random traces followed the two-byte recurrence with 19 missed shifts.
All 154 enemy states matched the predicted integer positions and
frame counters, including the draw, range and hop fractions where
applicable.

To check both clocks on ten streams, set `maru` to the pinned
Maru RTA-rules movie and run

```sh
nice ionice -c 3 uv run --no-project tools/check_draw_clock.py \
  "$core" "$rom" "$happy" "$n1" "$maru" > /tmp/draw-clock.txt
nice ionice -c 3 lake env lean --run tools/leg_clock.lean /tmp/draw-clock.txt
```

The checker compares all seven random bytes and the timer phase
after each frame from the seed. It reports individual missed frames.
All eight intervals matched the Lean prices in each of HappyLee,
N1 and Maru. A 64-frame pause after frame 194 left the first six
pairs unchanged through 8-2 control on frame 11,041. This replay
then diverged and did not reach the next cut within the test.
Pausing for 64 frames after 17,756 leaves four active ticks from
spawn to draw across 68 elapsed frames. This changes the draw to
8 and the range to 33. Pausing for 62 frames after 17,754 selects
65. These variations test the clock independently of the earliest
schedule. They share movie prefixes and provide no general bound
on missed shifts.

For a separate controlled test, restore HappyLee's frame 17,821,
place Mario on the bridge and vary the speed class and A hold.
With the injury timer set, 105 synthetic jumps gave 4,189 airborne
updates before landing or contact. All matched Lean's packed
position and velocity. With the original injury timer the critical
jump instead entered the death routine on frame 17,831. The
invulnerable control reached the axe on 17,865. These RAM edits
test the projection and are excluded from the controller witnesses.


### Controller-only early release search

```sh
nice ionice -c 3 uv run --no-project tools/check_early_release.py \
  "$core" "$rom" "$happy" "$n1" > /tmp/early.csv 2> /tmp/early.log
```

Keep HappyLee through frame 17,743. Hold B and Right until 17,843.
Vary a preceding A press over every start from 17,744 through
17,820 and lengths 1–35 ending no later than 17,820. Include no
preceding press. Release A on 17,821, press it on 17,822–17,843
and then use neutral input for 180 frames.

Of 2,101 schedules, 671 launched the fast jump from the bridge.
All 671 reached X = 4720 + 16/256, Y = 85 + 8/256 on 17,831 and
entered death. None of the 2,101 reached the axe by 18,023. The
CSV retains every attempt. Two launches, starting the preceding
press on 17,751 for 15 frames and 17,783 for 13 frames, also
matched from power-on. Both original endings and their one-frame
truncations serve as controls. The RAM observations bracket the
collision at frame boundaries. The schedules share a long prefix
and cover only this family of approaches.

## Which writes can change the flame timer?

[TimerWrites](../Speedrun/TimerWrites.lean) scans every byte offset of
the supplied 32 KiB PRG, including data and unaligned starts. The local
generator packs each 256-byte page into a little-endian natural.
`fetch` reads operands across page boundaries. A trace requires all
three instruction bytes in PRG. The kernel checks the scan and the
proof handles address wrap and all four mirrors of internal RAM.

For documented 6502 absolute writes, including read-modify-write
instructions, the following list covers every possible hit on $078F
under the index bounds. The index must be below 128 for bases
$0690–$06FF and below 46 for $0700–$078F, including mirrors.
Larger indices elsewhere are allowed.

| Addressing | Instruction addresses | Effect on $078F |
| --- | --- | --- |
| Direct | $C3AF, $C4B9, $C5C9, $C644, $C6F7 | Frenzy timer reload |
| $0780,X | $8FED, $8113 | Clear or decrement at X = 15 |
| $078A,X | $BA63, $C568, $C9AC, $CA4E, $D0C5, $D136, $D407 | Shared with slot 5 |

`TimerCode.elapsed` proves the countdown for arbitrary projected
store histories up to the first flame load and again while the delay
remains positive. Before it, allow zero stores at setup and slot 5
erasure. After it, exclude another setup until Bowser. Charge any
other indexed store in the table with X = 5 to a live sixth slot
on entry to its handler. The [allocation argument](#can-slot-5-erase-the-delay)
rules out that history. Timer service decrements a nonzero byte. Indirect writes must land below physical page seven or
outside internal RAM. Zero page and stack writes are disjoint.

The model assumes these restrictions and that gameplay can be
projected to such histories. It does not prove instruction reachability,
the absence of undocumented opcodes or the bounds on indices. The
witness `TimerCode.ticking` uses the actual decrement instruction.
The integrated theorem remains `GlobalRun.allocatedInputOptimal`.

The isolated timer sweep also forces an erase in each of the six
slots after a fresh delay. Only slot 5 clears the timer and allows
a second flame in slot 1. An empty slot 5 stalls at record 53 even
with a zero timer. The forced erase does not establish reachability.

### Can another enemy reload the delay?

[FrenzyCode](../tools/frenzy.lean.in) checks the ROM's initialisation
table for 55 IDs in each of six slots. Only IDs 18 and 20–23 reach
$C7A0. The second table selects a handler. The first instructions
of all five handlers require a zero timer to proceed. Lean checks
this for arbitrary guard RAM and registers. A positive control
takes both jumps and passes the guard for ID 21 at zero.

Before the first flame, the timer is zero. Here the proof uses the
aligned records before offset 51 in the castle enemy stream, allowing
even page selectors and hard-mode records. None supplies those IDs or
the prerequisite actors in the model. Assume the other sources are
limited to the IDs and actor dependencies in `Source`, with repeated
requests derived from an earlier source. After the first flame, the
countdown excludes a successful guard until expiry regardless of ID.

The projection assumes the two dispatches match the simplified CPU
state seeded with the slot and ID, and that each direct store requires
a successful guard with the same timer value. A jump into the middle
of a handler would require a separate argument.

Run the isolated guard checks with

```sh
nice ionice -c 3 uv run tools/check_frenzy_guards.py "$rom"
```

At each of $C26C and $C7A0, all 9,180 nonzero cases retained their
timer (six IDs, six slots and 255 values). At zero, 29 of 36 cases
reloaded it at each entry point.

### Can slot 5 erase the delay?

[VacancyCode.Last.empty](../tools/vacancy.lean.in) starts with
the area clear at $90CC. The projected history allows attempts
to fill slot 5 by ordinary records, groups, plants and fish.
The castle stream has no ordinary type $2E and the other three
allocators stop before slot 5. For row-14 transfers the proof checks
the destination path at $C231 for offsets 9 and 44. Before the
first flame, a fallback with no frenzy or vine leaves the flag
unchanged. Once the flame is active, assume cursor 53 until the
Bowser record is taken. The ROM returns at $C163 even with a
pending frenzy. It cannot reach the fallback in slot 5 there.

For the object queue assume no pending command at entry and only
activations after offset 74. This excludes the earlier fish launch.
The only later queue command in the castle data is at offset 82.
Its stop handler clears the flag. The history excludes other writers,
including power-ups, vines, duplicates and stale queue commands.
An erase through a handler that never needed a live slot would also
fall outside the argument.

Run [the isolated CPU sweep](../tools/check_sixth.py) with

```sh
nice ionice -c 3 uv run tools/check_sixth.py "$rom"
```

All 20,286 probes kept slot 5 empty. Offset 44 with the normal
latch transferred, and the other six cursor and latch combinations
returned at $C163. Clearing the latch at 44 or injecting the enemy
terminator allowed a flame at timer zero. Queue indices 8 and 9
activated the slot. Index 10 cleared it.

### Checking the histories in QuickNES

Use a separate clean checkout of the [pinned core](../tools/README.md)
as `$traced` and the unmodified library as `$core`.

```sh
nice ionice -c 3 git -C "$traced" apply --unidiff-zero \
  "$PWD/tools/quicknes-timer.patch"
nice ionice -c 3 make -C "$traced" -j4
nice ionice -c 3 uv run --no-project tools/check_timer_writes.py \
  "$core" "$traced/quicknes_libretro.so" "$rom" "$happy" "$maru"
```

[The harness](../tools/check_timer_writes.py) checks each absolute
and indirect store from the final room's timer reset through the
instruction that assigns Bowser's ID. It rejects trace overflow,
timer mismatches and any difference in frame-end RAM from the stock
core. Each generated suffix replaces the final room inputs with
`jump_trials(4)`'s late double jump. The four histories share prefixes.

| Approach | Reset | Flame | Bowser | Absolute | Indirect | Timer at Bowser |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| HappyLee | 17467 | 17742 | 17755 | 99633 | 546 | 194 |
| HappyLee entry, generated | 17467 | 17770 | 17781 | 108816 | 546 | 196 |
| Maru | 17478 | 17756 | 17770 | 100151 | 559 | 193 |
| Maru entry, generated | 17478 | 17781 | 17792 | 108823 | 546 | 196 |

All four reached maxima of 14 and 26 in the two index bands.
Each loaded 207 once and decremented once per frame thereafter.
The harness follows both dispatches to the guard by frame, slot
and ID. Each original replay reached the ID 21 guard 37 times and
each generated suffix reached it 33 times. Only the first visit
passed in each run. IDs 5 and 12 each initialised once per run.

The front index at $0368 changed from zero to 36 on frame 17474
for both HappyLee starts and 17485 for both Maru starts. The store
at $9077 with Y = 104 cleared it on frames 17490 and 17501 respectively.
This contradicts the earlier assumption that the index remained zero
from the initial room clear. The current model allows arbitrary RAM
on entry to the later page clear.

At the sampled instructions before Bowser, the queue and sixth live
byte remained zero. All four histories dispatched slot 5 at offsets
9, 21, 27, 37, 49, 51 and 53. The last of these occurred 13, 11, 14
and 11 times in table order. The separate frame-end test in
[check_castle.py](../tools/check_castle.py) found no nonzero queue,
slot 5 flag or front index at pending cursors 49, 51 and 53 across
256 generated final-room trials, including the failed approaches.
