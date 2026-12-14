# Which NTSC routes can beat frame 17,865?

The target here is **axe contact** in the World NTSC ROM, measured
from power-on in QuickNES with the [published movie alignment](../tools/README.md).
It differs from the last necessary input, the sprite disappearance
and native PAL timing. The results use progressively stronger assumptions.

* [WarpRoute](../Speedrun/WarpRoute.lean) rules out every other
  world order in a relaxed graph. This includes walking through
  all worlds and taking the early World 5 warp.
* [WholeRun](../Speedrun/WholeRun.lean) reduces a faster run on
  1 → 4 → 8 to four remaining cases under additional assumptions.
  Adding [enemy and contact bounds](rebound.md) in
  [Warps](../Speedrun/Warps.lean) rules out the 8-2 case and leaves
  1-2, 4-2 and 8-4 open.
* [FourTwo](../Speedrun/FourTwo.lean) adds the post-wall condition
  in 1-2 and [two camera-offset patterns and a roof descent](four-two.md)
  or [two vine projections](four-two.md#the-vine)
  in 4-2. Under these assumptions any faster run must reach the axe
  within 2,643 ticks of 8-4 control. The proof charges 15,221 frames
  for everything before 8-4. The reference uses 2,644 more ticks.
* [AnyPercent](../Speedrun/AnyPercent.lean) uses [local wall clip
  and reversal bounds](wall.md) in place of the 1-2 checkpoint.
  Adding the [five castle room projections](world84.md) gives
  a global minimum of 17,865 in this combined model.

## How much depends on the 4-2 contact proof?

[SearchRun](../Speedrun/SearchRun.lean) keeps the world-store log
and the aggregate detour or walk prices below. On the target order,
it adds a direct split model with [an open 4-2 search](four-two.md#an-earlier-card-in-the-relaxation)
alongside the existing interval model. The direct splits keep the
1-2 tunnel, the 8-2 enemy condition, the other level costs and the
castle journey. The search uses the detailed opening and abstract
recovery. It requires no classification of the wall contact.

This changes the sharp axe bound to **17,844**. That is an axe
frame in a weaker model, independent of the last-input result.
The example has an impossible first push under the ordinary
approach assumptions. This experiment tells us why eliminating
alternative world orders alone cannot prove the target time.

[GlobalClocks](../Speedrun/GlobalClocks.lean) proves that any
improvement in this larger model must use Worlds 1 → 4 → 8,
with exactly two world changes at scroll positions of at least
2,816 and 768. The same order and scroll bounds apply to a tie.
For a strict improvement there must be a single 4-2 contact, with
1,047–1,051 movement updates in the two rooms. Each eligible
transition has only one possible enabled tick on its local clock.

| Segment | Enabled tick | Mandatory lag | Earliest elapsed |
| --- | ---: | ---: | ---: |
| 1-2 | 2,034 | 3 | 2,037 |
| 4-2 | 1,866 | 4 | 1,870 |
| 8-1 | 3,045 | 1 | 3,046 |
| 8-2 with enemy coverage | 2,142 | 1 | 2,143 |
| 8-3 | 2,100 | 1 | 2,101 |

Only the 4-2 transition advances a frame rule. Optional delays
across the eight splits can consume up to 20 frames in total.
The enabled ticks exclude those delays. No greedy choice of
intermediate times is required.

[RoutePrices](../Speedrun/RoutePrices.lean) retains the chosen
castle rooms in the direct projection. Every faster history admits
such a projection. [NearCastle](../Speedrun/NearCastle.lean)
classifies journeys from the fresh start within 41 ticks of the
castle minimum. A wrong pipe costs at least 42 ticks. The tighter
20-frame budget above then gives the following complete list.
Each row has a matching witness in the relaxation.

| 8-4 rooms between start and final | Minimum 8-4 | Earliest axe |
| --- | ---: | ---: |
| Raised, turn, pool | 2,644 | 17,844 |
| Pool | 2,645 | 17,845 |
| Turn, pool | 2,647 | 17,847 |
| Raised, pool | 2,647 | 17,847 |

The castle assumptions still exclude a bypass of the third loop.
All four examples share the same prescribed 4-2 displacement.
The room choices are mathematical projections. A world-store log
alone does not establish the detailed timing or movement evidence.

With the collision code contracts, `WorldStore.globalContact`
also requires the same projected splits to admit a contender which
escapes every listed contact certificate. The approach deadlines
apply when the matching movement and probe traces are supplied.
An unclassified correction or a missing trace can evade the tests.
The ROM checks `storeSearch`, `storeClocks` and `storePrices`
specialise the route, timing and example results. The generic
`globalContact` takes collision contracts as parameters.
`ContactCode.uncovered` supplies them from the NTSC program.

[ContactCode.contactOptimal](../tools/global-contact.lean.in) in
`tools/prove_global.py` uses the checked world stores as the transition
relation of `MotionRun`. This joins the 17,865-frame lower bound
and the tie restrictions to the contact classification below.
The world stores and all ten [contact contracts](../tools/contact-contracts.lean.in)
use the same [32 KiB program](../tools/cartridge.lean.in).
Lean checks the [lookup shortcuts](../tools/contact-image.lean.in)
against that program for every address. Separately, the driver compares
all 32,768 executable lookup results with the locally supplied PRG.
The extraction and digest check are outside Lean. The proof still needs
a projection of gameplay into the model, including contact coverage.
The witness now supplies the [replayed 4-2 rooms](four-two.md#replaying-the-475-tick-warp-room)
and a direct clock with 1,063 movement updates. Its 4-2 card uses
tick 1887, so it needs no classification for the earlier tick 1866.

### Which splits are forced on a tie?

[ContactClock](../Speedrun/ContactClock.lean) proves the following
split times for every tie with a direct record in the original
`FourTwo.Rooms` model, including the vine and late-warp alternatives.
The same result holds in `TimedRun`, where the direct record must
include both rooms and the 4-2 contact condition is local. This
model has no interval alternative. Detours retain the aggregate
or walk charges.

| Leg | Frames charged | End frame | Boundary |
| --- | ---: | ---: | --- |
| 1-1 from power-on | 1,942 | 1,942 | 1-2 intro load |
| 1-2 | 2,037 | 3,979 | 4-1 control |
| 4-1 | 2,061 | 6,040 | 4-2 intro load |
| 4-2 | 1,891 | 7,931 | 8-1 control |
| 8-1 | 3,046 | 10,977 | 8-2 control |
| 8-2 | 2,143 | 13,120 | 8-3 control |
| 8-3 | 2,101 | 15,221 | 8-4 control |
| 8-4 | 2,644 | 17,865 | Axe |

`directSchedule` forces the two enabled transition ticks to 2034
and 1887. Movement can take 1,273–1,293 updates in 1-2 and
1,052–1,072 in 4-2. These are necessary windows. The theorem
does not establish feasibility at every integer in each window.
The castle must use the five-room itinerary.

`RoomCoverage.lower` requires contact evidence for every qualifying
candidate at the actual pipe tick if that tick is at most 576.
The result is a 577-update main-room lower bound independent of
the other levels. The roof needs at least 475 more updates.
The witness uses 588 and 475. It gives no reason to assume the
contact evidence is available on every faster cartridge trajectory.

### Which contacts does the run actually need to explain?

[RecordedRun](../Speedrun/RecordedRun.lean) gives the same
17,865-frame minimum and tie splits while asking for evidence
only at impacts recorded by the main-room camera model.
`TimedRun.recorded` converts every earlier timed record.

The difference concerns the quantifiers. A pair of times can pass
the timing and distance tests without being a contact in the run.
[RecordedBump](../Speedrun/RecordedBump.lean) carries evidence on
each recorded impact and release. If the pipe is reached by
update 576, the camera and displacement budgets force exactly
one such pair. The proof recovers its motion prefix, camera lead,
recovery trace and evidence from the same series. It no longer
needs an explanation for other candidate pairs.

`BumpEvidence` accepts the earlier contact arguments, linked
retreats, the [eight-move check](four-two.md#can-eight-rapid-moves-cross-the-wall)
and a [descent across separated advances](four-two.md#separated-advances-at-the-second-room-clock).
The recorded proof also accepts a
[restart or a landing at the wall](four-two.md#interruptions-at-the-second-room-clock).
These checks apply whenever the recorded drift meets their
local conditions.
`ContactCode.recorded` specialises the global theorem to the
World NTSC cartridge. The split witness takes 588 updates to the
pipe, so it does not exercise the early-contact condition.
`ContactCode.rejectsRecorded` checks that the synthetic 574-update
position history cannot supply a valid record. The remaining
problem is to derive the model's event series and one of the
allowed explanations from arbitrary play.

The earlier clock condition matters at equality. [shiftedTie](../Speedrun/ContactTie.lean)
exhibits an artificial tie in the older clock-dependent projection.
The synthetic eight-push trace fits its local displacement and
recovery bounds. It spends 1,870 frames in 4-2 and 2,665 in 8-4.
The late castle makes `FastClocks` false, so `Classified` requires
no evidence about the early pipe. `syntheticUncovered` proves that
the same trace cannot satisfy room-local coverage under the code
contracts. This is a limit of the older model's tie conclusions.
It gives no controller sequence and does not beat the minimum.

After `lake build`, run the world-store and contact checks with
`uv run --no-project tools/prove_global.py --contact-only "$rom"` or
omit the flag for the full suite. Both commands generate the cartridge
module in a temporary directory. The contact check includes the full
movement proofs and can take several minutes and several GiB of RAM.

### Which late releases still need a collision explanation?

[windowOptimal](../Speedrun/WindowRun.lean) proves the same
17,865-frame minimum and tie splits. It changes how a recorded
4-2 contact can be checked. The world-store log, alternate-route
charges, other levels and roof assumptions stay the same.
`ContactCode.windows` instantiates it with the World NTSC code
contracts. `ContactCode.rejectsWindow` rejects the synthetic
574-tick room. The 588-tick witness still avoids these early
checks entirely.

The earlier clocks use [SecondSpan](../Speedrun/SecondSpan.lean).
For the remaining clocks, consider a first-wall impact ending in
[466, 469). Supply the approach calls before pixel 468, pipe entry
and 24 recovery moves including the five detailed calls. Given
the first set of local checks, [shallowRelease](../Speedrun/ShallowRelease.lean)
proves that any remaining case must fit one row.

| Main ticks | Pipe pixel | Latest release tick | Release position in pixels |
| ---: | ---: | ---: | ---: |
| 575 | 1348 | 211 | [474 3/16, 477) |
| 576 | 1349 | 212 | [475 3/16, 478) |
| 576 | 1348 | 213 | [474 3/16, 479) |

The drift must lose 384 to 975 subpixels relative to one pixel
per move. It lasts at least nine moves, or ten for pipe pixel
1349. For ten or more moves with loss below 512, the release
position must also be below pixel 467 plus the number of moves.

* For eight moves, the camera forces pipe pixel 1348 and at
  most 207 subpixels of loss. The first and last advances each
  gain at least 49. Check a flight, restart, landing or the
  original eight probes.
* For longer drifts, [shiftPair](../Speedrun/ShiftPair.lean) finds
  advances seven moves apart whenever loss is below 384.
  [Deep releases](landing-resets.md#which-4-2-drifts-need-a-landing-check)
  can force a pair even at higher loss. When a qualifying pair
  exists and loss is at most 511, check one flight, one restart
  or a landing. [WideLanding](../Speedrun/WideLanding.lean)
  uses the preceding input mask for negative speed and checks
  the next move if it gains more than 64 subpixels.

### What survives the direction and recovery checks?

[lateGate](../Speedrun/LateGate.lean) finds separated advances
through 463 subpixels of loss, with one exception. In a nine-move
drift Mario can start in the final 16 subpixels of pixel 467,
advance 17–32 subpixels on each of the first two moves, then
gain at least 241 on every remaining move. The
[direction check](landing-resets.md#can-two-small-moves-lead-to-seven-pushes)
excludes that pattern under linked movement and collision
observations. `SmallLoss` asks for those observations in the
exception and a flight, restart or landing check for a separated
pair. This raises the minimum loss to 464 subpixels and the
minimum drift length to ten moves.

[releaseCap](../Speedrun/ReleaseCap.lean) derives the one-pixel
limit on each move from the horizontal prefix and timing bounds.
It charges an acceleration followed by a reset separately from
one continuing to release. The velocity at release is unrestricted
by this lemma. The approach and camera bounds then limit the gain
between the impact and release pixels to ten. Recovery move two
must retain positive speed to produce enough camera lead.

If that move ends before pixel 478, `SecondCheck` asks for a top or
foot contact, or two linked updates starting in the top row.
The cartridge contracts contradict positive speed in that case.
The first two recovery moves gain at most 96 subpixels, so release
must reach pixel 477 plus 160 subpixels.

Under these checks, [finalWindow](../Speedrun/ReleaseWindow.lean)
forces the main room to take 576 ticks and the impact to occur at
tick 200 in pixel 468. An earlier card then needs exactly 475 roof
ticks. Release positions below are in 1/256 pixel units.

| Release tick | Pipe pixel | Release position | Loss in subpixels |
| ---: | ---: | ---: | ---: |
| 212 | 1348 or 1349 | [122272, 122416) | 464–607 |
| 213 | 1348 | [122464, 122624) | 464–671 |

At pipe pixel 1349 the release must also be below 122368.
These are intermediate bounds. For either row, `LateCheck` now
accepts a [single pair check](../Speedrun/FinalTrace.lean).
Under that check neither row is possible.

### How can one check cover every early clock?

[firstWallOptimal](../Speedrun/FirstWallRun.lean) gives the same
17,865-frame minimum and tie splits without dividing the first-wall
argument into room clocks. It applies to competitive recorded
impacts ending in [466, 469). Before pixel 468 it needs the approach
calls. The [recovery evidence](../Speedrun/FirstWallRange.lean)
depends on the release tick.

* Through tick 212, check recovery move two if it ends in [474, 478).
  This applies even at low drift loss. The position bound then
  suffices for the time budget without extending the 21-move trace.
* At tick 213, [LateRecovery](../Speedrun/LateRecovery.lean)
  needs extra observations only at 576 main ticks and less than
  624 subpixels past pixel 1348. Check pipe entry below 384
  subpixels of overshoot. The fast case below needs one or four
  movement calls. Only in that case, and only at pipe pixel 1348,
  extend recovery to 24 moves.
* At tick 214, check pipe entry only if impact was by tick 200,
  the room took 576 ticks and overshoot was under 240 subpixels.
* From tick 215, the basic 21-move trace suffices.

The argument allows a longer drift because only the positions
through move twelve matter for finding the two advances. Each
additional move can contribute at most one pixel under the
[revised clock bound](../Speedrun/ReleaseCap.lean). The basic
recovery costs at least 7,136 subpixels. Starting at tick 215,
the remaining time forces enough progress even after granting
this fastest recovery.

Lean bounds the drift to 9–15 moves and the loss to
671 subpixels. [FinalPair](../Speedrun/FinalPair.lean) then finds
two advances seven to nine moves apart. Each gains at least 97
subpixels, except that the first move of the drift can qualify
with 33 under an extra position condition. The proof needs linked
movement and collision observations for one qualifying pair.
[LastCheck](../Speedrun/FinalTrace.lean) allows a flight, a trace
through the first landing probe, or a restart or landing account.

The original `BumpEvidence` remains available at any impact and
is required outside the first-wall range. `ContactCode.firstWall`
checks the theorem against the NTSC contracts. `rejectsFirstWall`
excludes the synthetic 574-tick example. The 588-tick witness
never triggers the early checks. Deriving the observations from
arbitrary cartridge play remains open.

### Which calls matter at release tick 213?

A recovery that loses at least 7,520 subpixels in the first 21
moves already costs too much to evade the release bound.
[RecoveryBand](../Speedrun/RecoveryBand.lean) proves that a cheaper
recovery must advance on every move from 15 through 19. The
respective incoming packed speeds must be at least 5,344, 5,656,
5,944, 6,200 and 6,312. Move 20 needs at least 5,344 on entry.
The 6,312 bound from move 19 failed the same deficit check for
move 20. The speed byte must reach 25 on move 16
or 17 by [cappedPrice](../Speedrun/WalkCap.lean).

In that fast case, [check move 15 or 16](../Speedrun/RecoveryTail.lean).
If move 15 ends at speed byte 25 or above while facing away from
Right, check that move. It would have crossed the walking cap
without turning Right. Otherwise check move 16. A right-facing
acceleration adds at most 228 units, and a speed below 6,400
can gain at most 456. Either way, speed after move 16 is bounded
by 6,855, giving at least 7,216 subpixels of recovery loss.
For overshoot below 544 subpixels, also check moves 17–19 if
move 16 ends facing Right.

[RawRecovery](../Speedrun/RawRecovery.lean) derives those calls
from the pad-entry RAM and the ROM fragments. The recent history
only needs to explain how the current speed was attained. Even
four moves earlier, the speed bound was below the required
threshold. [RecoveryCache](../Speedrun/RecoveryCache.lean) follows
neutral coasting back to a friction call, which writes the saved
magnitude. The direction update sets Right for positive speed.

[PadMotion](../Speedrun/PadMotion.lean) runs the input split, jump
gate, selector, movement dispatch, ground animation when applicable,
friction and horizontal integration. [SharedExit](../Speedrun/SharedExit.lean)
proves that a contract and its continuation see the same CPU exit.
The saved pad and collision mask are unrestricted. The proof still
needs ordinary dry movement, linked RAM fields across the omitted
instructions, a recovery trace and the observed collision outcome.
`ContactCode.padDispatch` proves that at the dispatcher entry,
for states 0, 1 and 2, the NTSC movement path runs exactly when
`$070B` is zero. If a skipped update leaves X unchanged, the
progress bound already rules out a cheap recovery.

### Can we derive the whole recovery trace?

[PadTrace](../Speedrun/PadTrace.lean) gives a second way to supply
the recovery evidence. `ContactCode.padTrace` starts at the final
push and proves the movement inequalities for any number of linked
updates. `ContactCode.padFirstWall` gives both the 21-move trace
and the first-wall check. `Chain.record` inserts the event into the
series used by the global proof. For releases through tick 212 the
second probe uses the same packed velocity as the second result
of the chain. For tick 213 and a 576-tick finish before pixel 1349,
supply three more moves to cover the 24-move bound.

The push clears the high speed byte. The saved magnitude at
`$0700` can still be any byte. Even then, animation either preserves
both velocity bytes or clears both, and the land friction tables
allow a gain of at most 456 units from rest. Whenever the signed
speed byte becomes positive, friction has written its magnitude
or neutral airborne movement has preserved a previously correct
value. Induction then allows the tighter acceleration bounds
at positive speed without assuming a fresh cache at the wall.

The chain still needs a push with a signed speed byte
between −40 and zero, a starting X of at least 128 pixels on each update, dry
movement, and a linked direction call at positive speed. It links
position, velocity, facing and saved magnitude across the omitted
code. It allows a collision to cancel progress and clear the speed
byte, or a skipped move to make no forward progress and preserve
velocity and cache. A forward collision correction needs separate
treatment. Approach, pipe entry, camera and contact evidence remain
premises. We have not proved that all cartridge runs admit a chain.

Run `uv run tools/check_pad_motion.py "$rom" > pad-motion.tsv` after
`lake build` for the [py65 comparison](../tools/check_pad_motion.py).
It compares the Lean fragments to continuous execution from `$B0E9`
to `$B141` before collision. The original 12,288 synthetic cases
cover every saved pad, four masks, three movement states, two
facings and both previous A-button states. The original timer
choice was tied to speed. The second pass varies it separately.
These passes overlap.

Another 13,824 cases pair each of 1,536 reset states with nine
saved magnitudes. Changing only the saved magnitude from zero
changed the output velocity in 3,612 of 12,288 comparisons.
This is a count on the synthetic grid. It says nothing about the
frequency of such states in play. A further 512 controls cover
all 256 saved values on neutral airborne movement and Right.
Neutral preserved every byte and Right refreshed it.

All 38,915 active cases matched position, signed packed speed,
facing and saved magnitude. Increasing either expected speed or
expected magnitude by one failed every active comparison. Six
controls with `$070B` set to 1 or 255 left position and speed unchanged
in py65 and failed the active dispatch check in Lean. The 38,921
rows test the fragments before collision. They do not establish
reachability from power-on or verify the links between moves.

### Can a wall reset leave net forward progress?

Yes. At signed speed byte 17 the movement routine adds 272
subpixels. A wall on the right takes back 256 and clears the
speed byte. Mario has advanced 16 subpixels even though the
next move starts with only the fractional velocity left.

[WallRecovery](../Speedrun/WallRecovery.lean) covers this case.
`Walls.record` accepts a movement followed by the NTSC handler
at `$DF4B`. The chain starts after the last push from the left.
On a left-side call it requires an exit timer other than 16,
which excludes another push and can also exclude an unchanged
timer of 16. Right-side calls allow either branch. The upper
coordinate margin rules out a wrap through pixel zero.
`ContactCode.wallFields` verifies that the handler preserves facing,
saved magnitude and fractional velocity on every branch.

For a reset with positive net displacement, the proof rounds up
the displacement to a speed byte and uses at least 711 packed
units, the largest next speed from a cleared byte. This value
bounds movement in the trace. RAM still holds the actual reset
speed. The one-pixel correction subtracts the displacement
produced by a speed byte of 16. This leaves enough room to prove
the acceleration inequalities.
Through move 19, any such substitute is below 5,344 and cannot
stand in for a required fast observation. `ContactCode.wallFirstWall`
checks the resulting first-wall evidence.

There is a stronger check on cheap recoveries. Split the 21 moves
at any non-positive speed byte after moves 1 through 20. Restart
the acceleration bound from the actual speed there. Adding the
two losses costs at least 7,648 subpixels for every split.
`ContactCode.wallRecovery` therefore gives the original movement
trace with actual velocities through move 20 whenever the loss
is below 7,648. This includes the critical case below 7,520.
The argument does not exclude a reset on the final move.

Run `uv run tools/check_wall_progress.py "$rom" > wall.tsv` to
repeat the synthetic py65 test. It executes the handler and
reconstructs the preceding integration arithmetically. All 15,552
cases matched, including the mask, timer and speed writes.
Of 3,936 right-wall resets, 2,304 still advanced, by up to 384
subpixels. The 15, 16 and 17 controls gave −16, 0 and +16.
The left-wall controls also produced 1,536 advances on 3,936
resets. The test checks neither reachability nor which wall the
background probes select.

### From a controller state to a recorded wall event

[replayOptimal](../Speedrun/ReplayRun.lean) gives the same global
17,865-frame minimum, route and tie splits. For a main room of at
most 576 ticks, `ReplayEvent.linked` takes one sequence of pad-entry
CPU states spanning impact, drift and at least 21 recovery moves.
It derives the impact and drift inequalities and the recovery
trace on that same sequence. The position margins follow from
the start, pipe deadline, impact at or beyond pixel 466 and the
room speed cap. `ReplayEvent.recorded` retains the existing route
for other evidence. Later rooms still use `FirstWallRoom`, so
the 588-tick witness does not exercise the new replay branch.
`ContactCode.replay` and `ContactCode.segment` check the global
theorem and the local projection against the World NTSC image.

[LinkedRecovery](../Speedrun/LinkedRecovery.lean) joins the pad
and movement fragments to the direction routine at `$B141`. From
`$B14C` the [scroll path](../Speedrun/RecoveryScroll.lean) follows
calls and returns to the background entry at `$DC64`. Three indexed
sprite stores could otherwise overwrite the X fraction at `$0400`.
The proof checks the player index saved across the offscreen
calculation and the relative sprite routine. A control changes
the index to 72 and makes the `$03B8,Y` store overwrite that byte.
[TransitWitness](../Speedrun/TransitWitness.lean) checks that the
control path admits an unclamped execution. It uses arbitrary
store values in the abstract parts of the path.

[BackgroundRecovery](../Speedrun/BackgroundRecovery.lean) follows
an indexed execution from `$DC64` to return, including ordinary
helpers, head blocks and coin tails. It excludes axe and climbing
tails and requires the block slot to be 0 or 1 on entry. Facing
is now protected alongside direction, position, velocity and
saved magnitude. The routine either preserves those fields or
ends with one wall handler. Both a call and a tail transfer count.
Only on paths reaching that handler do we interpret the exit bytes.

| Exit observation | Consequence |
| --- | --- |
| `$00 = 255`, `$57 = 0` | Right-wall impact, subtract one pixel |
| `$00 = 0`, `$0785 = 16`, `$57 = 0` | Push from the left, add one pixel |
| Neither mark | No correction on an ordinary pass |

[DriftReplay](../Speedrun/DriftReplay.lean) requires the last drift
update itself to produce the push. During recovery no later wall
may carry the push mark. A timer already at 16 is harmless on a
pass. The signed speed interpretation assumes the usual lower
limit of −40 on entry to the handler.

[ReplayApproach](../Speedrun/ReplayApproach.lean) now uses the same
pad states for the first six moves after impact. On a move starting
below pixel 468, a cleared speed byte together with net progress
requires a push from the left. The incoming speed is still too low
to pay for a backwards correction and finish ahead. Restarting the
drift bound at the reset limits the remaining distance. Combined
with the pipe budget, this puts the exit at pixel 463 or later.
The one-pixel cap puts it strictly below 469.

Only those advancing pushes need a geometry explanation. A side
path is excluded by the existing column check. For a foot transfer
the two probes must reach the correction path from `$DD0A`. The
cartridge proof checks that two empty reads cannot do this. The
probe column is one pixel left of the exit, so both feet read
empty in the assumed layout. `ContactCode.footEdge` rules out
the transfer at 467 and exhibits one at 468 with Y = 172. This
is a local CPU witness. Its reachability from power-on is open.

[WallSites](../Speedrun/WallSites.lean) derives the choice of probe
and its column from the background path. `Sites.follows` projects
each matched collision that reaches the wall to a walk ending
at the handler. `Sites.Walk.locate` proves that a transfer must
have visited `$DCF6` and a call must have visited `$DD5E`. The coin
exit at `$DD1A` can bypass the feet but cannot reach the wall.
`ContactCode.sites` checks the edges at 192 caller addresses.
Two negative controls redirect branches past the required entries.

For an advancing push in the window above, `Sites.record` adds
local observations to a walk with the tick's background entry RAM,
event list and exit RAM. The probe position follows from preservation
through the helpers and the one-pixel correction. At the foot entry
we still need the small-player index, height evidence and CPU
probes through the transfer to the handler. At the side entry
we need the height, small-player index, exclusion of the pickup
exit and the left probe result or continuation through the right
probes. Landing can change Y between these entries. We need one
matching walk with these observations and a block buffer history.

[WallCells](../Speedrun/WallCells.lean) derives the tiles from
`Draw.FieldTo` through row 11. The renderer and initial clear use
the same cartridge as the route proof. We assume the camera is
no further right than Mario and either a fresh prefix or enough
scroll to satisfy `96 + r + loss < edge`. Writes to the tracked
cells must follow the model of draws, clears and restores. In
column 29, rows 4–9 are empty. Row 10 can hold a coin ($C2) and
row 11 can hold floor ($54). Either can be empty. At X = 462–467
a live coin blocks the second foot probe at Y = 160–175 or takes
the left side pickup exit at Y = 168–183 on the checked paths.
The link from that exit to the abstract walk remains an assumption.

`ContactCode.footPush` checks a local path from the foot probes at
X = 468, Y = 172 to a marked handler exit at X = 469. It starts
with movement direction 2 and zero horizontal speed. This does
not establish a reachable controller sequence for the push.

The model still allows either branch at many tests and abstracts
stores, stack traffic and some registers. It requires a bounded
impact speed, dry ordinary movement, an unclamped scroll path,
links across omitted instructions and preservation of the tracked
fields from background exit to the next pad entry. A skipped recovery
move may preserve those fields. The camera inequality, geometry,
selected contacts and pipe observations remain inputs,
as do the broader route and timing assumptions. Coverage of
arbitrary play remains open.

### Can the floor push Mario before pixel 468?

Yes, in a constructed state. `ContactCode.floorEdge` checks the
foot entry at X = 466 with direction 2, zero horizontal speed, the
coin cleared and the floor present. Y = 180 gives no advancing
push. Y = 181 pushes Mario to 467. `ContactCode.fallEdge` links
gravity to the foot entry with intervening code omitted. From
Y = 175 at speed 1,288 subpixels per tick and gravity 144, a
fraction of 247 gives Y = 180 and 248 gives Y = 181.

[Descent.overshoot](../Speedrun/WallSites.lean) considers a dry
descent from Y = 112–176 with speed at most 1,024 if already at
176. Reaching 181 or deeper requires Y = 175, fraction at least
241, speed 1,281–1,295 and saved fall acceleration above 128.
The result must be Y = 181 with fraction at most 14.

`ContactCode.cleanFloor` rules this out if the faster falls follow
the [fast flight model](../Speedrun/CoastPhase.lean) with a hold
of 1–32 ticks and a launch pixel other than 7 modulo 8. Any launch
fraction is allowed. We have yet to show that every competitive
approach meets these conditions. A push from a constructed state
does not establish a faster movie.

```sh
nice ionice -c 3 uv run tools/check_wall_coin.py "$rom" > coin.tsv
nice ionice -c 3 uv run tools/check_wall_coin.py --gravity "$rom" > gravity.tsv
```

These py65 tests use synthetic RAM with only column 29 populated.
The first pairs coin and floor presence at X = 462–467 and
Y = 168–183 with direction 2 and zero speeds. All 384 calls
matched, including 192 pickups and 18 advancing foot pushes.
Only Y = 181–183 with the coin cleared and floor present gave
these pushes. The second runs gravity then background collision
at X = 466, Y = 175 with the coin cleared and floor present.
Across all 256 fractions and speeds 1,280–1,295, exactly the 120
cases with speed plus fraction at least 1,536 pushed forward.
The other 3,976 snapped to Y = 176. Both grids reproduced identical
rows on a second run.

### Can an ordinary jump reach the deep landing?

For a crossing from Y < 176 to Y ≥ 181,
[FloorFlight](../Speedrun/FloorFlight.lean) leaves exactly two
windows in free flight. The speed is 1,288 in both. Age counts
completed gravity calls before the crossing.

| Jump | Hold | Age | Launch Y | Launch fraction |
| --- | ---: | ---: | ---: | ---: |
| Fast | 3 | 20 | 191 | 8–15 |
| Fast | 21 | 33 | 231 | 168–175 |

The dry launch at $B450 clears the fraction, excluding both.
[FloorCalls.project](../Speedrun/FloorCalls.lean) derives the
trajectory from the jump gate and linked $BF59 gravity calls.
It assumes a single release with 1–32 held updates, non-wrapping
heights in the stated range, and preservation of position and
speed between calls. No alignment of the launch pixel is needed.

Starting the tick at Y = 176 is different. A five-pixel move
suffices. A fast flight launched at Y ≤ 191 still cannot reach
181. Slow and medium jumps can if an earlier landing is missed.
`ContactCode.settleCode` verifies that $DD50–$DD5E clears both
speed bytes. `ContactCode.landingHeight` supplies the replay's
height condition given a linked final descent and either the
free flight above or a landing whose cleared speed survives to
the pad frame. The following test motivates a separate argument
for a missed landing.

```sh
nice ionice -c 3 uv run tools/check_floor_flight.py "$rom" > floor.tsv
```

This paired py65 test starts at Y = 176 with fraction 255, runs
the launch and airborne routines for each class and hold, and
checks every vertical update to the first return. It fixes X at
466 and omits earlier collisions. With the coin cleared, the first
probe either sees floor or has the floor removed. Both variants
then force one more gravity call and probe with floor present.
This isolates the effect of the landing even if normal dispatch
would skip gravity. Two runs gave identical rows.

With floor present all 96 landings cleared speed and none of the
next probes pushed. Removing the first floor produced 73 pushes.
Five started that extra move at exactly 176, with slow holds 15,
21 and 22 and medium holds 10 and 31. These controls illustrate
why free flight alone cannot justify the landing assumption.

### Can the previous landing be skipped?

The global replay proof now accepts a pair of linked foot probes
through [ApproachHeight.bounds](../Speedrun/WallSites.lean). It
does not require the floor to be present on either call.

* Suppose the current descent starts at Y = 176 and transfers to
  the wall handler at X = 462–467 below the landing window.
  The dry speed bound limits the new Y to 181 or 182.
* The renderer history allows either zero or $54 at $068D.
  `StopCode.gap` rules out that transfer from zero. Thus the
  current floor cell holds $54.
* Assume the cell could be cleared but could not be refilled
  between probes. Then the earlier cell also held $54.
  [Prior.stops](../Speedrun/FloorStop.lean) follows both feet
  from $DCF6 through tile classification, the spring and pipe
  tests and the speed stores to $DD5E. The speed becomes zero,
  so the proposed descent cannot reach Y = 181.

This requires an earlier descending small-player probe at
X = 461–467 and Y = 176–180 with the spring flag clear. If the
landing path runs, its speed bytes must survive to the next pad
frame. The proof allows arbitrary coin and button values. It
still needs evidence that these preceding calls and links cover
all competitive approaches.

`NoRefill.impact` excludes a redraw by the level parser given
the contact-free prefix, the camera bounds and at most 255
combined units of unspent and lost scroll. For other writes,
[FloorWrites](../Speedrun/FloorWrites.lean) checks every PRG
offset for documented absolute stores, including indexed stores
and RAM mirrors. Only $9D7B with X = 199 and $9D7F with X = 196
could directly store the accumulator into the floor cell. Both
are excluded under the control-flow assumptions below.

`StopCode.noRefill` excludes those two index combinations and
allows at most five absolute read-modify-write hits on $068D.
Even allowing arbitrary carry, five shifts, rotations, increments
or decrements cannot turn zero into $54. Six can in the arithmetic
model via 0 → 128 → 64 → 160 → 80 → 168 → 84. The proof requires
valid renderer histories at both ends and separate evidence that
other writes, including indirect stores, preserve or clear this
cell. An arbitrary restore from saved RAM remains outside this
argument.

```sh
nice ionice -c 3 uv run tools/check_floor_stop.py "$rom" > stops.tsv
```

The py65 check pairs floor, coin and Down settings with the same
random RAM and registers at each X, Y and speed. Per seed, 980
descending or stationary floor cases snapped to 176, grounded
Mario and cleared both speed bytes. All 140 rising floor cases
and 1,120 empty controls retained airborne state. Seeds 56656
and 56566 passed, and the default seed reproduced identical rows.
These calls begin at the feet, after head processing.

### Can code refill an empty floor cell?

[FloorFlow](../Speedrun/FloorFlow.lean) gives a second proof with
no limit on the number of writes and no restrictions on absolute
store indices. It requires the [incoming-edge model](../Speedrun/DispatchPath.lean),
documented instruction execution continuing to the next foot
probe and normal interrupt returns. The ROM checks are in
[the private template](../tools/floor-flow.lean.in). The cartridge
itself stays local.

The scan considers every PRG instruction start, including overlapping
decodes, and every byte index for absolute writes to internal RAM.
There are 23 candidate starts for $068D or a mirror.

| Candidates | Reason they cannot make floor from zero |
| ---: | --- |
| 9 | No incoming edge, including both STA candidates |
| 13 | ASL or LSR, each of which preserves zero |
| 1 | DEC at $A410 cannot continue to the next probe |

The last case matters. The dispatcher at $B04C reaches $A410
with accumulator 82 or 210. The DEC is followed by TXA at $A413
and LDX at $A414. The next opcode at $A417 is undocumented $33.
This argument says nothing about runs that execute undocumented
instructions or resume elsewhere after an interrupt.

[IndirectPath](../Speedrun/IndirectPath.lean) checks both documented
indirect STA modes at every PRG byte, including overlapping decodes.
Of 130 candidates, 82 fail the continuation check and 39 more lack
an incoming path. The remaining nine all use STA (zp),Y. These
include the five literal edits and one restore below, the renderer
at $94F7, the title copy at $871C and the reset loop at $90DC.

The cartridge checker supplies `IndirectCode.backward` and
`IndirectCode.audit` to `IndirectPath.sites`. Entry assumes normal
returns and interrupt resumption, the modelled RAM jump paths
and documented instructions. The dispatcher allows every input.
Continuation requires up to 16 documented instructions, stopping at
a control transfer and requiring a JSR to target PRG. Either branch
direction is allowed. A corrupted return address or execution in
RAM could violate these hypotheses.

[IndirectPointer](../Speedrun/IndirectPointer.lean) derives the
pointer bounds used by `IndirectPath.highPage` from local execution
histories. `PointerCode.resetSite` singles out $90DC for writes to
$0700–$07FF or their RAM mirrors. `PointerCode.world` applies this
to the tracked world and menu bytes, requiring the reset contract
only at that instruction.

* Each title store has address $0300 + i with i below 314. The
  loop starts at $870E and allows arbitrary PPU data each pass.
* The collision probe starting at $E404 passes a five-bit column
  to $9BE1, for any accumulator and carry. The five literal edits
  need the resulting $07 to survive until their store.
* The renderer either initialises the column at $900A or increments
  and masks it at $92DB. If this column reaches $94D6 unchanged,
  $07 remains 5 across any number of modelled row iterations.
* The restore sets $07 to 5 from $BEE2 for every X. Excluding a
  write to the floor cell itself still needs the slot bounds below.

These proofs assume the indicated execution paths and the links
between them. In particular, running $9BE1 with a free accumulator
would be unsound. In py65, inputs $C0–$CF and $F0–$FF produce
page-seven addresses or mirrors even with a zero index. The check
below exercises all 256 direct helper inputs, 512 probe inputs,
256 restore indices, two title data patterns and all 13 renderer
rows after initialisation and both increment branches for every
input byte. It uses flat memory without interrupts.

For indirect writes, the key property is that the floor byte $54
contains the bit pattern 10101. Logical shifts cannot introduce
that pattern. [FloorIndirect](../Speedrun/FloorIndirect.lean)
checks the five immediate loads followed by indirect stores at
$B9B5, $BD4B, $BE35, $DE20 and $E007. All write bytes without
the pattern, even if the destination is the floor cell.

The restore at $BEF4 uses saved data. In either block slot, with
valid column and row offsets, only column 29 modulo 32 and row 11
can address this cell. [FloorSave](../Speedrun/FloorSave.lean)
links the column helper at $9BE1, the index-14 head row calculation
at $E40B, the offset saves at $BD02 and the restore at $BEE2.
For Y = 14–189 the saved row offset is at most 160 and the
column offset is at most 223. Their sum cannot reach the required
397. This works for any saved tile.

`FlowCode.noRefill` needs a valid renderer history at each end.
It still assumes the stated execution paths, the links across
omitted code, preservation of saved offsets, and coverage of
other indirect writes. In particular a restore from stale or
corrupted slot data is outside the linked save proof.

```sh
nice ionice -c 3 uv run tools/check_indirect_pointer.py "$rom" > pointers.tsv
nice ionice -c 3 uv run tools/check_indirect_path.py "$rom" > indirect.tsv
nice ionice -c 3 uv run tools/check_floor_flow.py "$rom" > flow.tsv
nice ionice -c 3 uv run tools/check_jump_engine.py "$rom" --verbose > jumps.txt
```

Forcing the 23 absolute operations in py65 confirms that the two
STA instructions can write $54 if entered. None of 4,608 synthetic
dispatcher calls entered the excluded set. Both $A410 controls
reached $A417. The indirect checks include 15 immediate writes
and 4,160 restores across both slots, all buffer positions and
five saved bytes. Only the two slots with $54 at column 29, row
11 restored floor. Another 12,288 linked cases deliberately save
$54 regardless of the probed tile. The only 32 floor restores
were in column 29 at Y = 190–205. These are isolated routine
calls with no claim that a controller can set up those states.

### Testing the background and sprite paths

Run `uv run tools/check_wall_sites.py "$rom" > sites.tsv` to
check the two entry layouts independently of any movie. The grid
pairs a solid column with an empty map at X = 462–468, Y = 72–183,
both movement directions and zero horizontal and vertical speed.
All 3,136 synthetic calls matched. There were 2,874 calls without
a wall, 174 side calls and 88 foot transfers. All 44 rightward
pushes came through the feet at 468. In 24 side calls the height
at side entry differed from the initial height. Each trace lists
the PC, horizontal subpixels, Y, saved probe index and occupancy
flag for the checked cells at each entry. The test checks concrete
RAM and exits in py65. It does not construct Lean walk witnesses.

Run `uv run tools/check_background_fields.py "$rom" --from-direction`
and repeat with `--seed 917381`. The default seed is 56420.
Redirect stdout to a TSV file to keep each observation. Omit
`--from-direction` to isolate the background routine. The test
executes the NTSC code in py65 and compares it with the projected
field behaviour. It does not execute the Lean trace checker.

Each seed gives 7,560 states across five paired tile layouts.
Starting at `$B141` doubles the grid by testing both camera locks.
All 15,120 runs per seed reached `$B15D` without a clamp. Both
sets had 6,000 foot jumps and 1,776 side calls. Among those wall
exits, the marks identified 4,396 impacts, 2,716 pushes and 664
passes per seed. The remaining runs had 3,888 coin tails and
3,456 ordinary returns. Redirecting the final mask store to the
saved speed byte was detected. These are synthetic cases with
reconstructed movement deltas, without a reachability claim.

With a locked camera covering pixels 341–596 and neutral input,
the clamp controls moved 340 to 341 and 596 to 580. Pixel 597
went back to 341. The same switch occurred at both tested speeds
and fractions. These controls take the excluded path at `$B013`.

### Does the late recovery check exclude anything?

[RecoveryBoundary](../Speedrun/RecoveryBoundary.lean) constructs
synthetic 576-tick rooms with impact at tick 200 and release at
tick 213. All pass the opening, camera, motion prefix, 21-move
recovery and pipe budget checks. Positions use 1/256 pixel units.
The parameters `p` and `d` subtract subpixels from the impact and
release positions respectively.

| p | d | Drift loss | Pipe overshoot | First failed check |
| ---: | ---: | ---: | ---: | --- |
| 0 | 0 | 671 | 624 | Collision evidence for a pair |
| 0 | 1 | 672 | 623 | Recovery |
| 15 | 0 | 656 | 624 | Collision evidence for a pair |
| 15 | 16 | 672 | 608 | Recovery |

The last two examples keep every position on the 1/16-pixel grid.
In particular, the need for recovery evidence persists on that
grid. The construction joins independent movement segments and
does not show that a controller can produce any row.
`ContactCode.recoveryBoundary` also applies the selected movement
check to every member of the family, including rows where overshoot
would normally exempt it. All recoveries lose exactly 7,136
subpixels. The one selected call forces at least 7,216, so none
can match the ROM fragments under the stated entry conditions.

### Which contacts still matter for the global minimum?

[ClassifiedRun](../Speedrun/ClassifiedRun.lean) keeps the world-store
log and the off-route charges of `SearchRun`. On the direct route
it accepts interval evidence or a 4-2 search with contact evidence.
The latter only needs classification for the competitive clocks
above. Within the chosen trajectory it must cover **every** candidate
that meets the timing, camera and pipe tests. Different candidates
may use different certificates. This imposes no greedy choice at
the level boundaries.

In the same file, `motionMinimum` proves the 17,865-frame lower
bound and the same world order on a tie using `MotionRun`.
Its direct search can [derive the aggregate drift bound](four-two.md#deriving-the-aggregate-drift-bound)
from local movement inequalities after each impact. It still
requires the contact classification, camera, recovery and other
room assumptions, as well as the route and timing projections.
There is no proof yet that every controller history admits them.

With only the [first eight probes](four-two.md#how-much-does-the-first-eight-probe-check-buy)
and the specified pipe, impact and short recovery conditions at
the earliest room clock, `ContactCode.eightClock` raises the lower
end of the 4-2 movement window from 1,047 to 1,049 plus whole
pixels of pipe overshoot. Adding the
[separated advance checks](four-two.md#separated-advances-at-the-second-room-clock)
at the next clock raises this to 1,050 plus overshoot in
`ContactCode.secondSpan`. The 1,051-update deadline remains open
under these limited checks.

The [descent certificate](four-two.md#descending-into-the-first-wall)
takes the release height and follows the vertical updates at the
first wall. For lower entries the proof finds the first qualifying
pair of airborne moves itself. The two moves cannot both keep a
positive speed byte in the model. The proof permits a
[coin pickup](four-two.md#coin-pickup-on-a-recovery-move) to bypass
one expected collision. It still needs the impact position, a
release from a [foot push](four-two.md#checking-the-last-forward-foot-push)
or a [side push](four-two.md#checking-a-forward-side-push),
the trace links and the height-specific timing or drift evidence.
[Local movement updates](four-two.md#local-updates-from-the-last-crossing)
from the last crossing into pixel 469 can establish the release
region. An early jump there costs at least four pixels if the
ordinary ascent bounds apply, exceeding the budget for a release
at X ≥ 477. The proof also handles repeated jumps stopped by
the brick within four moves under the local probe assumptions.
Four rising moves against the wall cost at least 1,040 subpixels
even with one pickup for a cleared speed byte. With more speed
at launch, the linked gravity proof allows five moves on the
coin row and proves a loss of at least 1,120 subpixels if all
five keep rising. A [lower entry proof](four-two.md#counting-from-the-first-wall-reset)
allows all ordinary launch speeds and counts four moves from
the first wall reset. It replaces the one-pixel limit on each
drift move with a bound on total progress outside that window.
The short push, crossing, foot, rapid reset and pipe checks can
also [derive the individual cap](four-two.md#deriving-the-one-pixel-drift-cap)
from linked movement calls ending in a forward wall correction.
This still requires the overall drift budget and coverage of
the relevant runs by the model.
Other certificates can cover releases outside those conditions.

The [reset count proof](four-two.md#counting-separated-resets)
uses movement and recovery evidence to require at least eight
large resets for a release at pixel 477, nine at 478 and ten at
479. The [landing argument](four-two.md#landing-between-resets)
also covers two backwards corrections or a checked interruption
with ground contact or an ordinary relaunch. The count proof
needs vertical evidence only for sufficiently separated
resets and a check on a possible skid after four or five positive
moves. The [timing argument](four-two.md#how-early-the-first-reset-must-happen)
also rules out ordinary slow and medium approaches from the first
reset alone when the jump history and collision branches are known.
At least [seven resets on the final approach](four-two.md#seven-resets-on-the-final-approach)
are required after the last visit below pixel 469. Under the
collision and landing assumptions this also excludes uninterrupted
[fast jumps](four-two.md#fast-jumps-and-skipped-landings), including
six-pixel moves with a fractional launch height.
The [ground alignment proof](four-two.md#deriving-ground-alignment-from-the-previous-landing)
derives the height needed to exclude that skid from the previous
ordinary landing and intervening writes. Shorter releases use the
second recovery probe.

The [pipe certificate](four-two.md#ruling-out-a-second-recovery-reset)
covers a second recovery reset using the final pipe pixel and
recovery timing. This avoids classifying the intervening drift
contacts for those cases. The same pixel observation with the
shorter recovery window excludes a 572-tick main room, a drift
of fifteen or more moves, or a shortfall of at least 976 subpixels
during drift. The supplied 17,844-frame example also fails an
[independent pipe check](four-two.md#an-earlier-card-in-the-relaxation).

`ContactCode.earlierRooms` links these limits to the same earlier
`SearchRun` and the same cartridge. Given the final scroll trace and
recovery calls, the main room needs at least 573 updates and the
two rooms together need at least 1,048. Any warp room fitting the
remaining budget takes 475 to 478 updates. If the drift falls at least
896 subpixels (3½ pixels) short of one pixel per move, the main room
must take **576 updates** and finish at pixel 1,348. The drift lasts
11 or 12 moves after impact. The total is then exactly 1,051 updates,
leaving 475 for the warp room. These are necessary conditions.
The weaker model does not establish that the traces exist.

`classifiedMinimum` proves a lower bound of 17,865 frames to axe
contact and forces 1 → 4 → 8 for equality. `classifiedAttainable`
uses the interval witness and two allowed stores. The proof assumes
sound stores, the existing route and movement models, the collision
code contracts and the stated coverage. We have no proof that every
NES execution admits such a projection. The broader `SearchRun`
still has a 17,844-frame witness in the relaxation.

[ImpactJump](../Speedrun/ImpactJump.lean) supplies a new way to
classify contacts. Measure loss against 640 subpixels per update.
The budget through recovery is 21,616. Subtract at least 8,176 by
the opening, 7,136 for recovery and 8 × 384 for eight necessary
drift updates. That leaves **3,232** for the approach, impact and
extra drift time.

* Let update j end with the horizontal speed used for take-off on
  j+1. Count the launch as vertical update one. The probe at the
  end of update i has age i−j. The drift must include an advance
  starting no farther right than the impact, with another advance
  at least seven updates later.
* Below speed byte 25 the airborne calls stay below 25. Preserving
  facing bounds the increase at positive speed by 416 packed units
  once the speed byte is at least one. The proof allows a separate
  bound of 711 on the resulting velocity at lower speeds.
* A slow jump (byte below 16) needs at least ten updates to reach
  nonnegative vertical speed. The preceding move and nine airborne
  moves cost at least 2,992, plus 256 for the impact. Replacing
  airborne moves with extra drift updates cannot reduce this bound.
  Medium jumps need twelve updates and also exceed the budget.
  `ImpactRun.early` allows pauses and reversals during the drift.
* `ImpactRun.rising` connects the jump selector at `$b450` to the
  speed byte at `$0700` and the gravity bytes. It needs the cached
  magnitude to bound the preceding forward speed, a linked sequence
  of horizontal calls starting at or after update 50, a one-pixel
  left correction at impact, drift gains of at most one pixel per
  update and the gravity upper bound through at most eleven updates.
  For either slower class a qualifying advance must occur while
  rising. The proof does not exclude a side push or a vertical
  impulse that breaks these conditions.
* The [4-2 recovery bounds](four-two.md#second-resets-with-only-21-recovery-moves)
  narrow a slow second recovery move to eleven or twelve drift
  updates. The [retreat case](four-two.md#retreats-at-the-first-wall)
  with one other missed reset has a separate release window.
  [Linking the approach to the jump](four-two.md#can-the-approach-produce-that-jump)
  excludes that window at any launch height for an uninterrupted
  jump and linked descent in one row. The cartridge theorem
  `ContactCode.retreat` still requires the movement and contact
  hypotheses to rule out a particular play.
* `JumpCoverage` uses the weaker vertical envelope for gains known
  to be descending. Its other branch uses the existing fast
  `FootFlight` evidence at impact pixels 465–475. Neither branch
  establishes that the required collision observations always exist.
* [Rising corrections](four-two.md#can-ordinary-rising-motion-replace-a-foot-push)
  allow ordinary horizontal acceleration while rising. A slow or
  medium jump still requires a forward correction. For impacts
  at 466–468 the first such probe must be at 462–473. The new
  `ClearRise` alternative excludes it given the linked motion,
  vertical bound and clear left probes.
  [ArcCoverage](four-two.md#deriving-the-rising-height-and-checking-the-coin)
  derives the probe height from vertical movement and allows the
  coin to remain present, provided the preceding foot trace is
  linked to that coin.

### Could a restart spend the earlier frame rule?

[SearchRetries](../Speedrun/SearchRetries.lean) also admits a
checkpoint schedule on the direct route. It permits the ordinary
retry model, or a single uninterrupted 4-2 search with restarts
in the other intervals. This calculation uses the checkpoint
selector contract. It does not track two-player scheduling.

When the earlier 4-2 card is allowed, charge 17,844 plus at
least 21 per life lost elsewhere and 13 per life lost in 8-3.
The latter price comes from the deliberately cheap checkpoint
model that omits music and reload work. With any loss, the earliest
axe in this relaxation is 17,857. This example combines the same
unverified 4-2 contact with instantaneous full speed on the 8-3
restart. To beat 17,865 with a loss requires exactly one loss,
in 8-3. That interval has to fit in 2,114–2,121 frames.

[RestartWindow](../Speedrun/RestartWindow.lean) excludes this
last case under a short acceleration condition. The camera and
restart pages at the loss must both be zero. Even giving away
movement on the failed attempt and the entire door walk, the
229-frame minimum delay allows at most 1,355 movement updates.
At 640 subpixels per update after the first eleven, covering
3,368 pixels requires 2,048 subpixels in those eleven updates.

Allow an initial packed speed of 255 and gains of 456 every tick.
The first eleven moves can cover only 1,968 subpixels. The
restart needs at least 1,356 updates, making 8-3 cost at least
2,122 frames. Thus `Retry.noSavingWithLoss` proves an axe bound
of 17,865 with any loss under these assumptions. The acceleration
condition is needed only for a single loss in 8-3. It follows
from eleven linked horizontal frame updates from rest with
arbitrary inputs. The remaining distance, speed cap and absence
of extra forward displacements still require evidence.

## Deriving world order from writes to $075F

The local [combined proof](../tools/global-run.lean.in) reads the
World NTSC PRG from a user-supplied cartridge image. It gives
two conditional minima in QuickNES frames from power-on.

| Theorem | Quantity | Minimum | Axe frame of witness |
| --- | --- | ---: | ---: |
| `GlobalRun.axeOptimal` | Axe contact | 17,865 | 17,865 |
| `GlobalRun.inputOptimal` | Last necessary input | 17,844 | 17,866 |

Run from the repository root with the pinned Lean toolchain.

```sh
nice ionice -c 3 lake build --quiet
nice ionice -c 3 uv run --no-project tools/prove_global.py "$rom"
nice ionice -c 3 uv run --no-project tools/check_world_store.py "$rom"
nice ionice -c 3 uv run --no-project tools/check_continue.py "$rom"
nice ionice -c 3 uv run --no-project tools/continue_samples.py "$core" "$rom" "$happy"
```

The first script checks the PRG digest, generates temporary Lean
modules and imports them into the combined proof. It checks the
reported axioms. The generated files include cartridge data and
stay in a temporary directory. The Python extraction and the
correspondence of the instruction model to the NES remain trusted.

[WorldStore](../Speedrun/WorldStore.lean) starts in displayed World 1
and finishes at the World 8 axe. Each advance in the
finishing route must be one of two kinds of world-byte store.
The output byte determines the next world. The proof covers every
finite log of these changes, with no list of allowed destinations
in the input.

* For an ordinary castle, execute from $8461 to the call to $9C03.
  The timer must be zero and the old world byte below seven.
  The game increments the byte. This path cannot advance out of
  Minus World, whose byte is 35.
* For a pipe, require a tagged load and a [warp parser
  trace](warp-gate.md#which-records-can-create-a-trigger) in one
  of the three warp rooms. Use the resulting nonzero control
  byte and arbitrary horizontal position to run $DF0C through
  the store at $DF26. Even a control value of 1 or 5 is allowed,
  including the early warp to World 5.

For every other order the proof applies the aggregate charge
below or the separate full-walk distance bound. It obtains the
graph edges from the two ROM routines. For 1 → 4 → 8 it uses
the interval ledger and the [8-4 parser and axe
test](world84.md). The last-input version adds the final jump
and [collision assumptions](last-input.md). The same ROM
supplies the code for the world stores, castle and collision check.

An axe tie forces 1 → 4 → 8. The camera must reach at least 2,816
pixels in the first warp room and 768 in the second. A single
trigger increment from zero cannot select World 4 or 8, so a
text write is necessary. The corresponding parser columns are
198 in 1-2 and either 70 or 230 in 4-2. The two scroll bounds are
attained separately in the projection by writing the text and
selecting a left pipe. The log and movement ledger share the
world order. They do not share a frame-by-frame camera state.
These witnesses do not show that the pipes are reachable at
exactly those scroll positions.

As a calibration, `GlobalRun.walk` constructs all seven ordinary
world changes from the ROM. Granting the distance-only walk
discount of 4,587 pixels admits an axe time of 17,866. This is
a deliberately optimistic cost for checking that the proof
includes non-warp routes.

The independent py65 test of these two stores checks all
65,536 combinations of world and timer bytes and all 256 X bytes
for each of six control values. Injecting control 2 reaches
World 8 from the left pipe. Four mutations test sensitivity to
the final-world guard, pipe boundary and both store addresses.

### Which instructions can change the world bytes?

[WorldBytes.routes](../tools/world-writes.lean.in) starts from the
writes that produced the finishing player's world. It allows a copy
from any earlier world history, including after a swap, game over or
continue. [WorldWrites.project](../Speedrun/WorldWrites.lean) reduces
this history to a world order. `GlobalRun.sameRoutes` proves equality
with the separate player model below at the level of world orders
and camera bounds. Both `axeOptimal` and `inputOptimal` use the scan.

The kernel checks every offset of the 32 KiB PRG, including data and
overlapping instructions, for documented absolute 6502 writes. This
includes read-modify-write instructions, address wrap and RAM mirrors.
The table gives every candidate under the index bounds.

| Physical byte | Absolute write PCs |
| --- | --- |
| $075F active | $830E, $8478, $929E, $DF26 |
| $0766 other | $8311, $92A2, **$A61D** |
| $07FC menu | $8493 |
| $07FD saved | $9254 |

**$A61D decodes as ROR $0766.** Forcing execution here in py65
rotated 6 to 3 with carry clear. `WorldBytes.isolatedData` proves
there is no incoming edge under three control-flow assumptions.

* Sequential execution advances by one to three bytes. At $A61A
  AND takes two bytes. At $A61B the opcode is undocumented. At
  $A61C a JSR would return to $A61F. None lands at $A61D.
* Relative branches use a signed byte displacement from the next
  instruction. Lean checks every offset, even inside other code.
* Other transfers resume ordinary execution, take a consecutive
  little-endian pair from PRG, use the [jump routine](#can-a-jump-table-read-wrap)
  below, or jump through another internal RAM pointer. The pair
  for $A61D does not occur anywhere in PRG. This covers direct jumps
  and calls, vectors and normal returns. Untracked computed
  destinations and corrupted stacks remain outside the argument.

The py65 check takes every candidate branch and uses the disassembler
for instruction lengths. Mutations introduced a forward branch, a
backward branch, a return address and an address pair. All four
introduced the expected incoming edge.

The other sites require the local behaviour of
the corresponding routine. In particular, the two advances require
the matching victory or pipe execution, and copies must carry an
earlier byte. Reaching the unlock branch early permits arbitrary
output. The end-game and Minus World checks rule this out.

For bases below $2000, reduce the base modulo $800 before using
these exclusive index limits. Elsewhere any byte index is allowed.

| Base | Limit | Largest index in the five traces |
| --- | ---: | ---: |
| $0660–$06FF | 99 | 14 |
| $0700–$077F except the two below | 21 | 2 |
| $075A and $0761 | 7 | 6 |
| $0780–$07CF | 76 | 34 |
| $07D0–$07DC | 37 | 35 |
| $07DD–$07FD | 31 | 23 |

An initial limit of 31 for $07D7 failed on frame 194 at $8F75.
Index 36 still lands below the menu byte. Index 37 hits it.
The limits remain assumptions, as do complete instruction fetch
from PRG, documented opcodes and coverage of relevant indirect
writes by the RAM clear at $90CC.

One of the indexed writes, $981E, has a separate
[castle renderer check](#can-the-castle-renderer-overwrite-the-world-number).
The global scan still uses the common bounds above.

At cold start assume $07DC is 255 after the PPU waits. Lean runs
from $8014 to the clear call. The first score digit fails the check,
so Y is 254. The [clear loop](../Speedrun/ClearCPU.lean) executes
for arbitrary Y and RAM. It clears page seven through $0700 + Y
inclusive, preserving higher bytes. This derives four initial
zeroes. A warm-start example with valid digits and signature $A5
leaves Y at 214, preserving $07FC and $07FD. Starting from such
a saved game is outside this timing result.

The py65 world-store check above compares all 256 starting Y values,
the instruction counts up to RTS and every byte of page seven.
With signature $A5 and five zero digits, a sixth digit of 9 preserved
the saved world. Values 10 and 255 cleared it. Changing the signature
to zero with digit 9 also cleared it.

For full traces use a separate clean checkout of the
[pinned QuickNES core](../tools/README.md) as `$traced`.

```sh
nice ionice -c 3 git -C "$traced" apply --unidiff-zero \
  "$PWD/tools/quicknes-world.patch"
nice ionice -c 3 make -C "$traced" -j4
nice ionice -c 3 uv run --no-project tools/check_world_writes.py \
  "$core" "$traced/quicknes_libretro.so" "$rom" "$happy" "$maru"
```

Each row is one schedule. The harness checks frame-end RAM against
the stock core, checks the score byte after frame one and prints
every tracked write, even if the value is unchanged. Counts include
dummy writes from read-modify-write instructions.

| Schedule | Frames | Absolute | Indirect | Tracked |
| --- | ---: | ---: | ---: | ---: |
| HappyLee | 17866 | 5940281 | 61389 | 8 |
| Maru | 17880 | 5864248 | 61377 | 8 |
| Two players, generated | 4152 | 778201 | 25119 | 21 |
| HappyLee opening, one player, continue | 9152 | 2975919 | 32140 | 12 |
| HappyLee opening, two players, continue | 11003 | 3299779 | 38668 | 22 |

Both movies had six initial clears and two pipe stores. The fourth
schedule saved byte 3 and restored it to both players. The fifth
exchanged bytes 3 and 0 five times. These are checks of particular
executions and share input prefixes.

### Can the castle renderer overwrite the world number?

Yes, with a stale object cursor. The loop stores to $06A1,X,
increments X and repeats until X equals 11. Starting at 10 writes
one tile. Starting at 11 writes 256 bytes. The latter reaches
both world numbers, the mode byte and much more.

[CastleRender](../Speedrun/CastleRender.lean) checks the 34 object
streams through the cartridge pointer tables. The castle handler
uses row F with bits 4–6 of the second byte equal to 2. Among
4,352 even offsets, two such records start the loop above row 10.
Both start at 13 and lie beyond the stream terminator.

| Pointer table index | Record address | Offset | Terminator offset |
| ---: | ---: | ---: | ---: |
| 1 | $AEDB | 148 | 120 |
| 9 | $A757 | 98 | 82 |

`Cursor.bound` allows a load at zero, a two-byte increment unless
the current byte is $FD, and any of the eleven maze rewind offsets
in any stream. Even keeping the terminator bound only for streams
1 and 9 suffices. `RenderCode.selected` checks the code from $9806
through the two calls that set up the row, then the loop from
$9815 until $9831. It proves that the loop preserves every byte
outside $06 and $06A1–$06AB. The proof assumes a normal call
path, a slot from 0 to 2, a matching castle record in the current
stream, a saved cursor with this history and continuity of $07
at the loop entry.

[CastleParser](../Speedrun/CastleParser.lean) derives the matching
record and cursor conditions from a history of parser operations.
`ParserCode.preserve` applies the result to the same renderer loop.
The checks cover the following steps.

* The test at $9511 cannot reach $951A on a terminator. The
  increment routine at $9589 advances by two modulo 256. At
  $9656 the game saves the old offset in the slot before calling
  the increment routine. A rewind uses the table read at $C0C5.
* At $9595 the game uses the incoming Y for a fresh slot and the
  saved byte for a continuing one. The history permits any earlier
  save in the same stream, even across maze rewinds.
* The projected classifier runs from $95A5 to $9616 on all 4,096
  combinations of the first low nibble and second byte. The
  dispatch sum never exceeds 97. The proof checks the addition
  at $965F and all 256 jump inputs, including indices beyond
  the 47 ordinary handlers. Both 18 and 146 reach $9806, but
  only 18 is in range. It requires the castle record bits above.

[ParserOuter](../Speedrun/ParserOuter.lean) checks the approach
from $9511 to both calls using the Lean interpreter. For any
successful execution to the object call at $9565, Y equals the
current cursor. All RAM outside $0729–$072B agrees with entry.
The skip call at $956E preserves the same bytes but can arrive
with Y one past the cursor.

`OuterCode.preserve` uses a history where each increment comes
from one of two paths. A direct skip must have passed the
terminator check at $9518. For a save, the interpreter follows
$9616 through the page and column decisions, the slot write
and the increment routine. Only a fresh slot can take this path.
Its second terminator check at $95A3 must have passed on the
current record. A continuing slot can still dispatch an earlier
record when the current cursor points at $FD.

[Classifier](../Speedrun/Classifier.lean) connects the projected
index to the instructions from $959D up to $9616. The interpreter
still sees the original RAM at the first read and the intervening
stores at each subsequent read. When the object pointer is in the
checked PRG range, repeated reads of the second byte agree. The
proof checks the formula against the projection for all 4,096
input combinations. It handles the $FD return separately, before
the first byte is masked. The second read increments Y modulo
256. A cursor history gives an even offset, so this increment
cannot wrap in a modelled castle call.

`OuterCode.preserve` now uses the interpreter from $9595 through
slot selection and classification. On reaching $9616, the cursor,
three slot statuses and slot selector are unchanged. The index is
the sum of A and $07 modulo 256 there. The proof checks both
paths to $965F, where the same sum comes from $00 and $07.
This removes the separate classifier preservation and index
assumptions.

The remaining assumptions include that the modelled paths cover
all increments, that a continuing slot retains a save from the
same stream, and that the selected slot and stream are consistent
at the instruction boundaries. The interpreter observes RAM and
the index at $9616. The caller supplies the slot in X again at
the next segment. The global scan still uses its common index
limits while these links to arbitrary gameplay remain open.

```sh
nice ionice -c 3 uv run tools/check_parser_outer.py "$rom" > outer.tsv
nice ionice -c 3 uv run tools/check_castle_parser.py "$rom" > parser.tsv
nice ionice -c 3 uv run tools/check_castle_render.py "$rom" > castle.tsv
```

The outer check starts at $950A in py65 with synthetic RAM.
It crosses all 256 offsets, three slots, four slot status bytes
and twelve combinations of record and parser state. Of 36,864
runs, 7,680 saved a new record, 4,608 skipped a record and
24,576 left the cursor unchanged. Among the skips, 1,536 arrived
with Y one past the cursor. The 3,072 terminator cases split
evenly between continuing dispatch and fresh return, with no
cursor advance in either case.

The parser check compares the executable Lean classifier with
py65 on all 65,536 byte pairs in each slot mode, each at one even
offset and the following odd offset. It checks $9511 separately
on the fresh path, then starts both modes at $9595 with matching
page and column. In each of the four groups 2,176 pairs return
without dispatch, 63,360 dispatch and 512 select the castle.
All 262,144 cases agree, including 1,024 starting at offset 255.
At $9616 the harness checks the slot in X and $08, all three slot
statuses, the current cursor and the index. It compares that index
with the value at $9664. A separate pass tests all 256 raw jump
inputs. These tests use synthetic RAM, including a RAM copy of the
object bytes, to vary the records independently of the ROM.

The renderer check starts at $9595 with synthetic RAM and runs through
the dispatcher to $9831. It tests all 62 castle-shaped even offsets,
three slots and six phases, giving 1,116 cases. The 36 ordinary
records before their terminators start at 0 or 6. For both stale
offsets, phase 4 writes 7 to $075F, $0766 **and** $0770. A further
16 controls vary just the row nibble in a private copy. This shows
why cursor provenance matters. No legal input reaching the corrupt
state or completing a faster run has been demonstrated.

### Can a jump-table read wrap?

Yes. [JumpEngine](../Speedrun/JumpEngine.lean) models calls to
$8E04. Let P be the return word on the stack, the address of the
JSR plus two. The routine pulls it into $04 and $05. With incoming
accumulator A, the destination bytes come from

* P + ((2A + 1) mod 256) for the low byte
* P + ((2A + 2) mod 256) for the high byte.

At A = 127 or 255 the two offsets are 255 and zero. Assuming that
every destination is a consecutive PRG pair would lose behaviours.
`WorldBytes.wrapped` proves that the call at $8234 with A = 127
targets $8EA9 and that this pair never occurs in the PRG. This is
an injected register value. Its reachability in play remains open.

`WorldBytes.engine` runs the 12 instructions up to the indirect JMP
with arbitrary registers, RAM and stack below the JSR word. It
checks the JMP opcode and operand at $8E16 and reads the destination
from $06 and $07. The proof assumes entry at $8E04 with both return
bytes intact and no intervening changes. It checks table addresses
are in PRG and considers every byte offset for the first read, even
those excluded by doubling A. `WorldBytes.calls` scans every PRG
offset for the JSR pattern. No dispatch can land directly at $A61D.
Other jumps still need a covered incoming edge. In particular, this
does not establish that all indirect jumps use the modelled routine.

Run the synthetic test and use a fresh [QuickNES checkout](../tools/README.md)
for the trace, separate from the world-write patch.

```sh
nice ionice -c 3 uv run tools/check_jump_engine.py "$rom"
nice ionice -c 3 git -C "$traced" apply --unidiff-zero \
  "$PWD/tools/quicknes-jump.patch"
nice ionice -c 3 make -C "$traced" -j4
nice ionice -c 3 uv run --no-project tools/check_jump_trace.py \
  "$core" "$traced/quicknes_libretro.so" "$rom" "$happy" "$maru"
```

The py65 test executes the JSR through the JMP for all 18 callers
and all 256 accumulator values. It varies SP with A. Of 4,608 calls,
36 wrapped and 20 of those reached targets absent as consecutive
pairs. There were 2,182 targets below PRG. The test stops at the
jump. It detected mutations to the second INY and the JMP operand.

| QuickNES schedule | Indirect jumps | Wrapped high byte |
| --- | ---: | ---: |
| HappyLee | 151365 | 0 |
| Maru | 150438 | 0 |
| Two players, generated | 16798 | 0 |
| HappyLee opening, one player, continue | 84103 | 0 |
| HappyLee opening, two players, continue | 90507 | 0 |

All jumps in these five traces used $8E16. The checker verifies
the caller, return bytes, stack pointer, final Y, saved pointer,
destination and frame-end RAM against the stock core. Both scripts
accept `--verbose` for individual observations.

### Can any other JMP read a destination from internal RAM?

`WorldBytes.onlyRAMJump` proves that every reachable indirect JMP
whose pointer is below $2000 must be at $8E16 in this model. The
scan includes unaligned instructions and all RAM mirrors. At any
other such JMP grant **every possible destination**. The only two
additional candidates are $D8BF reading $1EB5 and $DDC7 reading
$04F0. Forcing each to execute with pointer bytes $1D and $A6
in py65 reached the apparent world writer.

[WorldWrites.excludes](../Speedrun/DispatchPath.lean) proves by
induction that no incoming path reaches any of six addresses.

| Destination | Possible sequential predecessor |
| --- | --- |
| $A61D, $DDC7, $D8B8 | None |
| $D8BA | $D8B8 |
| $D8BC | $D8BA |
| $D8BF | $D8BC |

No PRG pair, relative branch or jump routine result enters this
set. The kernel checks the preceding three offsets of each address
using only the necessary opcode lengths. All other opcodes may
advance by one, two or three bytes. A return from a normal call
may use the caller's three-byte step. The py65 jump test above
independently recovers the same set with the disassembler.

The argument above assumes that the JMP at $8E16 comes through
the routine with an intact return address. The following extension
checks the approach to that JMP. Neither version covers arbitrary
transfers through I/O or cartridge expansion space, corrupted
returns or code execution outside PRG.

### Can a jump enter the middle of the routine?

The combined proof accepts either the original incoming edges or
a [dispatch path](../Speedrun/DispatchPath.lean). The latter records
the address of a JSR to $8E04 and keeps it while stepping through
the dispatch instructions. A jump through RAM at $8E16 without
such a record may go **anywhere**. `WorldBytes.tagged` proves that
every such path to $8E16 has a recorded caller. Both world-advance
witnesses use the new path model. The castle witness starts with
the JSR at $83A3 and accumulator 4, which selects $8461.

The proof checks all PRG offsets as possible sources of direct
calls, jumps, relative branches and indirect jumps through PRG.
It checks the three hardware vectors. Ordinary transfers must
have a corresponding PRG byte pair. JumpEngine has a separate
rule with byte wrapping. The sequential check covers the 19
bytes from $8E04 to $8E16, plus the two bytes immediately before
the routine. An instruction starting at $8E02 could advance to
$8E05, but no modelled path reaches $8E02.

A BRK at $8E03 would save $8E05. The vector leads to $FFF0.
After a three-byte ORA the next opcode is $1A at $FFF3. The
documented-opcode assumption excludes continuing past it. The
model grants arbitrary resumption if this byte check fails.
Replacing $1A with RTI in py65 resumed at $8E05. This is a
limitation for an argument covering undocumented instructions.

#### Recursive calls and enemy IDs

Of the 4,608 injected calls, six returned to $8E04 itself. A
second invocation would pop different stack bytes. The proof
therefore checks the inputs of the two relevant dispatchers.
All other call sites keep all 256 accumulator values.

| Caller | Recursive A values | Enemy IDs producing them |
| --- | --- | --- |
| $C88F | 59, 123, 187, 251 | 79, 143, 207 |
| $C907 | 63, 191 | 63, 191 |

Assume six slots, an outer ID below 79, and that each call uses
the ID calculation at $C882 or $C905. The
[local proof](../tools/dispatch-path.lean.in) checks these
calculations with unrelated state set to zero. It assumes the
inner call comes through the ordinary handler at $C8E0 for the
same slot. Only IDs 0 through 20 can select that handler.
Between dispatches, allow the ID to persist or be written
repeatedly by the erase at $C99C and the two low-bit stores at
$D9B9 and $E02D. Lean executes the short writer fragments with
arbitrary registers and RAM. They produce zero or one, so the
inner ID stays at most 20. Coverage of these writers and the
absence of interference with the stack and dispatch code remain
assumptions.

Run the isolated checks with

```sh
nice ionice -c 3 uv run tools/check_jump_entry.py "$rom"
```

The script also checks 3,072 enemy ID and slot combinations and
4,608 writer inputs. Mutations inject six alternative transfers
to $8E05. The QuickNES jump trace above pairs the enemy calls
within a frame and checks the ID against observed STA $16,X
writes in that slot. The schedules share prefixes.

| Schedule | Outer calls | Inner calls | Changes at $C99C | Changes at $D9B9 |
| --- | ---: | ---: | ---: | ---: |
| HappyLee | 36292 | 25165 | 10 | 17 |
| Maru | 33833 | 23389 | 11 | 16 |
| Two players, generated | 1611 | 357 | 0 | 0 |
| HappyLee opening, one player | 24024 | 18700 | 7 | 0 |
| HappyLee opening, two players | 24807 | 18648 | 5 | 0 |

The hypothesis that only erasure changes the ID failed on frame
9,017 of HappyLee. The low-bit operation changed 14 to 0. All
66 observed changes produced zero. The isolated tests also
exercise odd inputs, which produce one at both mask sites.

### Can a continue or a player swap skip worlds?

[Continue.iff_log](../Speedrun/Continue.lean) proves that the
possible finishing routes in the extended model are exactly
the routes in the world-store model. A route here is the chain
of advances that produced the finishing player's world byte.
It omits visits that the other player made on a different chain.
A tie constrains that chain, not the chronological list of all
visits in a two-player game.

The proof starts with three zero bytes for the active player,
the other player and the saved world. Each byte carries its
own route. The [ROM checks](../tools/continue.lean.in) execute
the following copies with arbitrary unrelated RAM and registers.

* At $9251 game over saves the active player's world to $07FD.
* At $82E0 the continue branch loads that byte. The call to
  $830E sets both players' world bytes. The model permits this
  at any time, even without A+Start.
* At $9282, if two-player mode is on and the other player has
  lives left, seven iterations exchange both records. Otherwise
  the routine leaves the worlds alone.

The model allows resets, repeated copies and arbitrary intervening
ordinary advances or warp stores. When a byte is copied, the route
that produced it follows it. This explains why taking a warp and
then continuing from the resulting world cannot remove that warp
from the finishing route. The proof grants copies for free. We
still assume the movement and timing charges for the retained
route, including after changes of player or a restart.

The title world selector would break the argument. The model
starts with $07FC clear and allows an arbitrary selection if the
test at $826C passes or if the victory routine reaches $8487.
The latter requires a displayed world of at least 8. We assume
World 8 victory requires the final axe. The only other reachable
candidate is Minus World. With world byte 35, both the warp
lookup and the area-zero continue lookup load water area $01.
The decoded room has neither a flagpole nor an axe or warp
source. Its transfers are tagged for Worlds 2, 3 and 7. The proof
assumes the ordinary room data, no unmodelled goal or transfer
and no other way to set the selector flag. It does not cover
a previously unlocked cartridge state or stray writes to RAM.

The py65 check covers 512 swap cases, all 256 save and restore
values, 3,072 continue cases and 24,576 menu cases. It also checks
both early outer pipes and a continue into Minus World. Six mutations
test sensitivity to changed branch conditions, addresses and offsets.
The QuickNES check compares Start and A+Start from power-on in
three paired scenarios. After a World 4 warp followed by generated
inputs, the one-player game saved World 4 and resumed it on frame
8,952. In the two-player game the last player was in World 1,
which was restored on frame 10,803. The generated-only two-player
pair restarted on frame 3,952. Plain Start always began in World 1.
These runs share inputs and are checks of specific histories.

### Charging time across player changes

[Chronology.minimum](../Speedrun/Chronology.lean) derives the
finishing route and time from one sequence of play. The local ROM
check instantiates it as `GlobalRun.chronological` and
`GlobalRun.chronologicalInput`. This is a separate proof from the
aggregate argument below. It assumes costs for individual episodes
and needs no whole-route timing inequality.

An episode ends at first control in the receiving world. The last
one ends at axe contact. Charge a frame to the active player only.
A swap exchanges unfinished episodes. A save copies the world
history. A continue gives both players that history with zero
unfinished frames. An advance consumes the active player's accrued
frames and checks the local cost. These boundaries group the
world-byte write with the following load. The model assumes this
grouping is possible.

For each of the three world records, Lean keeps the following sum
at or below elapsed time.

* Minimum time to reach that record's world by its recorded route.
* Unspent time of **both** players.
* Thirteen frames per loss billed in any closed schedule, including
  one discarded by a later reset or continue.

Using both balances prevents spending a parked player's time on
an advance. The value for each record is checked separately.
Copying a completed route does not require paying for it twice.

| First control at | History | Minimum frame |
| --- | --- | ---: |
| 4-1 | From 1 directly | 3,979 |
| 4-1 | Through 3 | 6,602 |
| 8-1 | From 1 through 4 directly | 7,931 |
| 8-1 | Any other order | 9,184 |

For the direct route, the three episodes cost at least 3,979,
3,952 and 9,934 frames. One bound allows Worlds 2, 5,
6 and 3-1 for free. Reaching 4 via 3 costs at least 3,132 plus
3,470 using the three ROM markers below. From there the coarse
4-1 and 4-2 charges add 2,582. Going via 7 costs at least 3,132
plus 6,632 before World 8. The alternative below uses only the
last two stages of Worlds 5, 6 and 7. After a detour we require 6,544
for the first three stages of World 8 and 2,644 for the castle.
The three cards here cover 8-2, 8-3 and 8-4.

Thus a different finishing order takes at least **18,372 frames**.
Even the one extra axe frame allowed by the last-input bound cannot
buy a detour or a billed loss. Lean constructs witnesses for both
minimum budgets in this model. These are existential movement and
clock witnesses. We still need to show that every execution has
the assumed local projections, particularly with unusual entry
phases, glitches, or an interrupted episode. Only losses explicitly
charged in a schedule contribute to the counter. The coarse legs
and discarded unfinished episodes may contain uncounted losses.

The QuickNES test in `tools/continue_samples.py` prints the
individual control frames. The reference reached first control at
194, 3,979 and 7,931. The four warp branches retained the first
two boundaries. After the title restart the paired runs regained
control at 9,108 (one player), 10,959 (two players) and 4,108
(generated two-player controls). The check distinguishes the
opening and halfway spawns from the two additional returns to
control at frames 653 and 1,046 in the 1-1 bonus route. This
checks the cuts in these schedules only.

### How little of 8-4 do we need to rule out detours?

[Detour.otherOrder](../Speedrun/Detour.lean) reduces the castle
assumptions for every finishing order other than 1 → 4 → 8. Keep
the chronological accounting above, including the option of continues.
By first control in 8-4 an alternative has already used at least
9,184 + 6,544 = 15,728 frames. To rule out a tie even at axe frame
17,866, the castle only needs to cost 2,139 frames.

Allow a pipe as soon as the destination record comes within 303
pixels of the camera origin. Ignore the maze fences, pipe positions,
acceleration, braking, enemy phases and the time to turn around.
Charge the net camera progress from the entry page at 2.5 pixels
per frame on land or 1.5 underwater. Charge 170 frames per land
transfer and 174 leaving the pool. Require arrival in the final
room to touch the axe, with at least 652 pixels of travel there.

| Leg | Minimum distance | Movement frames | Transfer |
| --- | ---: | ---: | ---: |
| Start to raised room | 1,025 | 410 | 170 |
| Raised room to turn | 449 | 180 | 170 |
| Turn to pool | 273 | 110 | 170 |
| Pool to final room | 753 | 502 | 174 |
| Final room to axe | 652 | 261 | 0 |

The table is a witness for **2,147 frames** in the relaxation.
`pipeCost` checks every pair of rooms, including backwards moves,
the page-1 retry and skips over intermediate rooms. It proves that
the leg and transfer cost at least the decrease in the remaining
price. Induction therefore gives the bound for arbitrary finite
itineraries. A leg may alternatively use the detailed movement
proof, so unusual camera movement already covered there is allowed.
`includeJourney` embeds every detailed castle journey.

[GlobalRun.relaxedOptimal](../tools/global-run.lean.in) gives
**17,875 frames** to the axe after a detour. With the final coast
bounded by 22 frames, `relaxedInputOptimal` gives **17,853 frames**
to last input. The respective direct-route minima remain 17,865
and 17,844 under the detailed assumptions. The nine-frame margin
for last input leaves little room for further concessions. These
bounds still assume the destination records, entry pages, travel
and transfer charges above or the detailed leg checks. In particular
the calculation does not rule out a glitch that reaches the axe
without entering the final room.

The [QuickNES castle test](../tools/check_castle.py) also checks
the camera against the cumulative allowance at every frame from
room entry until the pipe animation or the sample ends. Use the
`check_castle.py` command in [the castle notes](world84.md) and
save stderr for the per-sample results. Each `camera` line records
movie index, room, seed, outcome, elapsed frames and peak origin.
A reset adds the frame offset of the task change.

All 520 samples passed across two movies, four rooms and 65 input
sequences per starting state. The 157,484 elapsed frames include
80 samples reaching a pipe, 436 ending without entry or reset and
four swim resets. The first version stopped on a task change after
a missed swim pipe. The revised check follows the camera throughout
those samples and records the reset separately. The four resets
occurred in HappyLee seeds 39, 48 and 52 and Maru seed 51.
Synthetic two-frame probes accepted equality and rejected a
one-pixel excess in each room. These are paired input edits from
shared starting states. They leave other entry phases untested.

### How much earlier could 8-4 pipes become available?

[Lookahead.threshold](../Speedrun/Lookahead.lean) asks how far a
record can be from the camera and still rule out detours. It
varies the reach in the camera test, leaving the detailed movement
witnesses available on their original terms. Each camera leg may
use a different entry phase. The proof checks the remaining prices
for all pairs of rooms at the two critical limits.

| Reach in pixels | Relaxed castle witness | With 15,728 frames before 8-4 |
| ---: | ---: | ---: |
| 303 | 2,147 | 17,875 |
| 307 | 2,140 | 17,868 |
| 308 | 2,138 | 17,866 |
| 309 | 2,136 | 17,864 |

With the fixed pre-castle budget, 307 is the largest integer reach
that forces the axe strictly after 17,866. This rules out a last-input
tie because the coast can last 22 frames. For an axe tie alone the
limit is 308. The witnesses at larger reaches show where this argument
stops working. They do not establish a playable detour or even that
the earlier stages can attain the pre-castle budget together.

Alternatively, keep the ROM comparison at 303 and allow a camera
correction on each visit. `fromFrames` charges only forward scroll.
In subpixels, add the change in Mario's horizontal fraction to the
scroll distance and charge any excess over 640 on land or 384 in
water. Three pixels of accumulated corrections and less than one
pixel for the unknown starting fraction fit the four-pixel margin.
The proof needs this only up to the selected record. The extra
reach and the correction allowance spend the same margin.

The ROM theorems `correctedOptimal` and `correctedInputOptimal`
give detour bounds of 17,868 and 17,846 frames under this allowance.
All 520 QuickNES samples above needed zero correction. The
`credit` lines report each sample in subpixels. Synthetic checks
charge 128 for a three-pixel land step or two-pixel water step
with unchanged fraction and zero if the fraction drops by 128.

### Can we skip every bonus pipe and water stage in Worlds 5 to 7?

For this bound we can even give away the first two stages of each
world. [LateWorlds](../Speedrun/LateWorlds.lean) charges only the
last flag and axe rooms. This avoids assumptions about the bonus
pipe in 7-1 and the underwater exit in 7-2. The alternative applies
to a whole play history. It cannot be mixed with free Worlds 5
and 6 from the earlier argument.

The [local ROM check](../tools/world-three.lean.in) indexes backwards
from each next world's first area. This accounts for the separate
outdoor pipe area before 7-2. It verifies the object and enemy
addresses, the unique flag or axe column and the absence of enemy
stream area transfers in all six rooms. Each batch pays for two
columns together. With 24 columns initially present, column c
requires at least `32 * (c / 2 + 1) - 384` pixels of scrolling,
using integer division. In particular column 152 costs 2,080
pixels even though its own right edge would cost only 2,064.

| World | Flag column | Axe column | Minimum camera pixels | Frames |
| --- | ---: | ---: | ---: | ---: |
| 5 | 152 | 141 | 2,080 + 1,888 | 1,791 |
| 6 | 167 | 141 | 2,304 + 1,888 | 1,881 |
| 7 | 225 | 205 | 3,232 + 2,912 | 2,662 |

Deduct 256 pixels per pair and allow 2.5 pixels per frame.
Charge only two 153-frame entry screens with arbitrary phase.
Ignore timer conversion, all travel after the markers, castle
walks and the transitions into the next world. Lean constructs
equality cases in this relaxation. On 1 → 5 → 6 → 7 → 8, the
minimum at 8-1 is at least 3,132 + 1,791 + 1,881 + 2,662 = 9,466.
On 1 → 4 → 7 → 8 it is at least 3,979 + 2,582 + 2,662 = 9,223.
Both exceed the 9,184 needed for the overall detour bound.

This reasoning assumes that each room still requires its marker,
that the marker uses its decoded column, and that the entry screens
and camera travel are disjoint. The parser allows the camera and
column to rewind together by whole pages. The maze check below
accounts for the restored object cursor. A glitch that moves the object cursor to
the axe early without restoring the matching column would require
a separate argument.

#### Checking the camera assumptions

Run with the World NTSC ROM and the warpless movie from TASVideos
3728M after `lake build`.

```sh
nice ionice -c 3 uv run --no-project tools/late_samples.py "$rom" "$core" "$warpless"
```

The test checked 19,328 frame steps. It starts each room separately from power-on and inserts
0, 1, 7 or 21 neutral frames at first control. It checks every
observed step through the marker, death, interruption or exhaustion
of 1,800 further movie inputs. The schedules share prefixes. Each
cell reports elapsed frames from first control including the delay.

| Stage | Reference | +1 | +7 | +21 |
| --- | ---: | ---: | ---: | ---: |
| 5-3 | Marker 1011 | Death 600 | Death 438 | Death 479 |
| 5-4 | Marker 806 | Timeout 1801 | Death 281 | Marker 827 |
| 6-3 | Marker 987 | Death 424 | Death 430 | Death 444 |
| 6-4 | Marker 805 | Death 500 | Death 506 | Death 322 |
| 7-3 | Marker 1400 | Death 686 | Death 636 | Death 1405 |
| 7-4 | Marker 1232 | Timeout 1801 | Death 254 | Marker 1253 |

[Snapshot.sound](../Speedrun/Snapshot.lean) proves that the Lean
step checker preserves the parser accounting and projects onto
the camera movement relation. The first Python check rejected
6-4 at delay 7 on frame 193 of the room. The snapshot showed
task 8 between the 32-pixel debit and task 7. Counting the debit
once at task 8 preserves the bound. The Lean calibration rejects
a missing debit on either the split or ordinary path.

The six reference stages used no camera correction credit. For
each world the sum of the two stage maxima across these samples
was half a pixel. The frame projection permits 254 pixels plus
two starting fractions. Deaths and timeouts test only prefixes.
The checks do not establish universal coverage of camera effects,
card timing or marker necessity.

#### Can a failed maze bring the 7-4 axe closer?

[Maze.invariant](../Speedrun/Maze.lean) proves that any axe left
in the object stream still decodes at column **205** after any
number of ordinary record advances and modelled maze rewinds.
The chronological proof uses this result in the late-stage branch.

Grant failure at any of the eleven table entries whose world
comparison at $C0DB matches World 7. This drops the height,
grounding, page and counter conditions. Lean runs the rewind
routine at $C08C on arbitrary registers and RAM. It subtracts four
from the camera and parser page bytes modulo 256, clears the
object page latch and restores the cursor from $9BF8,Y.
Only offsets 14 and 50 are possible. The first record at either
offset assigns an absolute page. The intervening object page
therefore cannot affect the axe column.

The separate `Markers.mazePages` check executes the first fresh
slot from $9511 through the cursor advance at $9589 with the
7-4 pointer installed. From offset 14 it reaches offset 16 on
page 2. From offset 50 it reaches offset 52 on page 6. Both clear
the latch. A calibration starts at offset 52 on stale page zero.
That would put the axe at column 109. No route to that state has
been established.

This still assumes an in-range search index, the matching index
at the rewind call, ordinary record boundaries and the correct
room pointer. The byte subtraction alone does not rule out camera
underflow. The movement projection admits rewinds by whole pages
within the room. It also assumes that finishing requires an axe
record and that its decoded column is used for dispatch. Stale
active objects and unrelated writes could violate these premises.

Run the following after building, with the same warpless movie.

```sh
nice ionice -c 3 uv run --no-project tools/maze_samples.py "$rom" "$core" "$warpless"
```

Adding jump for three frames after each cut gives the following
QuickNES snapshots. The unchanged input passes all six tests and
reaches the axe at frame 56,463. The camera advances three pixels
on the same frame as the 1,024-pixel rewind.

| Cut | Rewind | Camera X | Parser column | Object cursor |
| ---: | ---: | --- | --- | --- |
| 55,652 | 55,656 | 1,169 → 148 | 96 → 32 | 52 → 14 |
| 56,080 | 56,084 | 2,194 → 1,173 | 160 → 96 | 102 → 50 |

For each cut the script continues with the original inputs or
splices in inputs from an earlier visit. Both first-maze trials
timed out at 57,656. The second-maze trials died at 57,555 and
56,495 respectively. The Lean step checker accepted 10,115
steps across all five runs. These are prefix tests. Neither
edited branch demonstrates a complete run after a rewind.

### Can a checkpoint save time?

For the direct order, [Retry.lower](../Speedrun/Retry.lean) proves
a lower bound of **17,865 + 13k frames** to the axe for a schedule
with k modelled life losses. A single loss puts the axe at frame
17,878 or later. Under the final jump assumption, a last input by
17,844 requires contact by 17,866. This excludes a tie by either
measure on these schedules. Other world orders still use the
separate coarse bounds.

The [local proof](../tools/continue.lean.in) executes the supplied
NTSC code from $91E9 to the call at $9212. For each direct level
and any camera page byte $071A, the restart page $075B is zero
until the camera reaches the table entry at $91BD. From equality
onwards it is the entry itself. The entries are 5 in 1-1, 6 in
1-2, 4-1 and 4-2, and zero throughout World 8.

The following assumptions connect this result to elapsed time.

* A failed attempt pays for reaching the camera page at up to
  2.5 pixels per frame before the fall. The next attempt starts
  40 pixels into the selected page. Induction bounds the total
  credit by 40 pixels per loss and gives zero credit in World 8.
* In a disjoint interval, take Y from at most 517 to at least
  1,024 at up to five pixels per frame. This models the ordinary
  fall through the check at $B179. Allow the seven-count lives
  timer any initial phase. These cost at least 102 and 127 frames
  respectively. Ignore all other restart work.
* The successful attempt pays the remaining distance and the
  charges in `Retry.Path`. These include the underground entrance,
  pipe and card costs where applicable. On interrupted stages we
  remove frame-rule alignment and allow failed movement to reduce
  the remaining flag timer. Only the 1-1 bonus path needs a door
  walk. In 8-4 charge a fresh castle journey after the last death.
  Uninterrupted stages use the ordinary interval assumptions.

The 13-frame margin is sharp for these assumptions. A synthetic
8-3 schedule loses a life immediately, moves 3,368 pixels in
1,348 frames and skips the door walk. Its 2,114 frames exceed
the ordinary 2,101 by 13. This is a calibration of the relaxation.

In the aggregate proof the world-byte history and the schedule
remain separate witnesses.
We have no derivation from all emulator traces that every relevant
loss is counted, that the disjoint charges apply after a teleport
or swap, or that arbitrary glitches respect these movement bounds.
`GlobalRun.budgets` preserves feasible elapsed times by allowing
slack. It makes no claim of identical play histories.

Run the following with the same core and movie as the other
[QuickNES checks](../tools/README.md).

```sh
nice ionice -c 3 uv run tools/check_checkpoint.py "$rom"
nice ionice -c 3 uv run --no-project tools/retry_samples.py "$core" "$rom" "$happy"
```

The py65 check covers 32 levels times 256 camera pages and detects
a mutated equality branch. The three QuickNES cases below include
a generated Start and Right+B run plus two held directions after
a movie prefix. Each reached a maximum fall step of five pixels.
These examples test specific histories and share some inputs.

| Controls | Peak X | Camera page | Fall | Reload | Control | Restart X |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Generated | 314 | 0 | 413 | 535 | 698 | 40 |
| Left after 3,188 | 1,750 | 6 | 3,307 | 3,429 | 3,594 | 1,576 |
| Right after 3,308 | 2,114 | 7 | 3,483 | 3,605 | 3,767 | 1,576 |

## World order without assuming optimal splits

The graph uses displayed world numbers. Ordinary progression goes to
the next world. From 1-2 allow Worlds 2, 3, 4, 5 and the NES Minus
World. From 4-2 allow Worlds 5, 6, 7, 8 and even another edge to
Minus World. The latter has only a self loop, so induction on finite
finishing trips excludes it. The [local ROM proof](warp-gate.md#which-warps-can-change-the-world)
checks the active warp edges under room and register assumptions.
An unexpected cross-world edge, a way out of Minus World, an unmodelled
world selection, memory corruption or completion outside
8-4 could invalidate it. The model assumes detours, deaths and
restarts still pay the listed minimum travel and timing costs.

Let c(i) be a lower bound for World i from load to next world
load, including startup in World 1 and ending at the axe in World 8.
Lean proves `other_bound` for arbitrary non-negative c. Every
different finishing itinerary costs at least

```
c(1) + c(8) + min(c(3) + c(4), c(4) + c(7), c(5) + c(7)).
```

This accounts for the possibility of bypassing World 4 entirely.
It never compares Mario's state at two different world entries.

[WorldCosts](../Speedrun/WorldCosts.lean) gives instant acceleration,
free backwards movement, no castle walk and no obstacles. The
ordinary cap is 2.5 pixels per frame. Only the first argument's
8-4 swim uses 1.5. Movement need only cover the stated net distances,
excluding teleports. For a flag stage the charge is 154 entry frames,
136 finish frames, movement and the remaining timer conversion.
Allow three free timer drops plus one per 24 movement ticks rounded
up. Moving more slowly to reduce the timer cannot lower that cost.
The 136 allows less than the ordinary 33 plus 107 finish ticks.

| World | First bound | Free 8-4 bound |
| --- | ---: | ---: |
| 1 | 3,132 | 3,132 |
| 2 | 0 | 0 |
| 3 | 5,929 | 5,929 |
| 4 | 0 | 2,582 |
| 5 | 0 | 2,328 |
| 6 | 0 | 0 |
| 7 | 6,632 | 6,632 |
| 8 | 8,938 | 6,544 |
| Cheapest different order | **17,999** | **18,187** |

The first relaxation admits 1 → 3 → 4 → 8 in exactly 17,999 and
1 → 4 → 8 in 12,070 (`tight`). The second charges only the first
three stages of World 8. Thus an arbitrary improvement in 8-4 still
cannot rescue another itinerary in the second model. Either argument
suffices. Both work without the detailed 1-1 proof.

### Can we ignore timers and all intermediate splits?

Yes. The third argument, `Aggregate.lower`, uses the second column
of costs headed “Free 8-4 bound” for its stage list and restores
8-4. It discards all timer conversion and allows running speed
underwater. The resulting nominal charges are as follows.

| World | Movement in pixels | Fixed frames | Total frames |
| --- | ---: | ---: | ---: |
| 1 | 3,800 | 1,240 | 2,760 |
| 3 | 10,120 | 1,024 | 5,072 |
| 4 | 3,500 | 832 | 2,232 |
| 5 | 4,450 | 290 | 2,070 |
| 7 | 11,900 | 1,276 | 6,036 |
| 8 | 15,480 | 1,704 | 7,896 |

Worlds 2 and 6 are free. The cheapest different order is
1 → 3 → 4 → 8 at **17,960 frames**. Only a single inequality
about the whole itinerary has to hold. Count two units per pixel
of required movement and five per disjoint fixed frame. The actual
aggregate must reach the nominal sum less a discount. A shortcut
in one world can be offset by extra travel in another. No world
has to meet its individual estimate.

On detours avoiding World 7 the model accepts 474 units, equal to
237 pixels or 94.8 frames. At 475 units the relaxation admits a tie
(`Aggregate.boundary`). Moving 32,900 pixels at the cap takes
13,160 frames and leaves 4,705 for overhead. This is a mathematical
witness in the relaxation.

Through World 7 the cheapest detour is 1 → 5 → 6 → 7 → 8.
Lean removes the World 7 charge, applies the world-order theorem
and adds back one visit. This gives **18,762 frames** before any
discount. `Aggregate.adaptive` therefore allows 4,484 units or
896.8 frames of savings anywhere, including all 834 fixed frames
in 8-4. At 4,485 units the model admits a tie with 35,630 pixels
of travel and 3,613 fixed frames (`Aggregate.thresholds`).

The full eight-world order also has an independent way to satisfy
`AnyPercent.Model`. The distance column alone sums to 49,250 pixels
or **19,700 frames**, even with Worlds 2 and 6 entirely free.
`Aggregate.walk_lower` discards every fixed cost and allows 4,587
pixels of shortcuts in the global theorem. One further pixel admits
a tie. The choice of bound can vary from run to run. Whether every
real execution satisfies at least one set of premises remains open.

### Can the closest detour get 3-1 for free?

Yes. The underground and cloud transfers in 3-1 make it useful to
have an argument independent of that stage's geometry.
[WorldThree.detour](../Speedrun/WorldThree.lean) gives away all of
3-1, all World 3 timer conversion and movement after the parser
loads the finish objects. It uses the free-castle charges outside
World 3 but restores 8-4 with running speed in water. The global
theorem now accepts this argument independently of the others.

The local check reads the World 3 area and pointer tables and the
three rooms' object and enemy streams. Lean checks the addresses,
decodes the row-13 page commands and finds no tagged transfers in
the three enemy streams. The third column below is the minimum
camera displacement needed for a paid parser call at the marker.
The last two columns give the baseline QuickNES observations.

| Stage | Marker column | Minimum px | Observed px | Ticks to marker |
| --- | ---: | ---: | ---: | ---: |
| 3-2 flag | 209 | 2,976 | 2,987 | 1,375 |
| 3-3 flag | 151 | 2,048 | 2,058 | 872 |
| 3-4 axe | 141 | 1,888 | 1,899 | 805 |

The camera starts with 24 columns loaded. Even the second column
of a batch requires credit through that column. This gives 6,912
pixels in total. Allow 74 pixels free. At 2.5 pixels per frame the
rest costs 2,736 ticks. With three 154-frame entries and two
136-frame flag transitions, World 3 costs at least 3,470 frames.
The cheapest different order now costs at least **17,866** from
3,132 + 3,470 + 2,582 + 8,682. With 75 free pixels, `boundary`
constructs a 3,469-frame World 3 projection.

`from_frames` allows 71 pixels of corrections across the three
rooms plus arbitrary starting fractions. For each frame take 256
times camera advance plus change in Mario's X fraction, and charge
only the excess over 640 subpixels. When the camera follows at
most the positive whole-pixel change in X and Mario respects the
speed cap, `ordinary` proves this excess is zero. A three-pixel
advance can be free if the fraction drops by at least 128.
The model still assumes normal room starts, that completing each
stage requires the decoded marker or a transfer, the parser
accounting, bounded total corrections and disjoint entry and exit
time. The ROM check does not prove these for every execution.

After `lake build`, run the first command for the local Lean proofs.
The second adds [HappyLee and Mars608's warpless
movie](https://tasvideos.org/3728M) and controlled input changes.

```sh
nice ionice -c 3 uv run --no-project tools/check_world_three.py ROM
nice ionice -c 3 uv run --no-project tools/check_world_three.py ROM --replay CORE WARPLESS.fm2
```

Each test replays from power-on, inserts neutral frames at the
selected stage's first control and checks every parser update up
to the marker or interruption. For the three baseline runs and
all nine variants the observed excess was zero. Only the 21-frame
delay in 3-4 reached a marker among the variants. The table gives
ticks and pixels for each variant, with pixels measured at the
last checked frame for interrupted runs. These prefixes test
accounting only.

| Stage | 1 frame | 7 frames | 21 frames |
| --- | ---: | ---: | ---: |
| 3-2 | 824 / 1,139 | 1,091 / 1,171 | 844 / 1,139 |
| 3-3 | 719 / 450 | 724 / 450 | 739 / 450 |
| 3-4 | 548 / 404 | 554 / 404 | 902 / 1,898 (axe loaded) |

### How little do we need for a warpless run?

[Warpless](../Speedrun/Warpless.lean) gives two further arguments.

* `through_both` charges only Worlds 3 and 7 and the first three
  stages of World 8 from the table. Their 5,929 + 6,632 + 6,544
  frames give **19,105** on every finishing path visiting both
  intervening worlds, including a warpless run.
* `warpless` discards the entire graph, timers and transition costs.
  Suppose the first 28 stages require an average of 1,600 pixels of
  movement after removing teleport distances and other free advances.
  At 2.5 pixels per frame, that already costs **17,920**. The exact
  cut for tying or beating 17,865 is at most 44,662 whole pixels
  across disjoint stretches. Lean checks witnesses either side of
  this cut. The average is a sufficient assumption. We have no ROM
  proof that all shortcuts preserve it.

### Geometry and timing premises

These are deliberately rounded down from ordinary stage geometry.
They are inputs to the proof. Lean does not derive them from a ROM
reachability calculation. Each pair below is distance in pixels and
initial timer credit. The latter is zero when conversion is omitted.

| Stage | Distance / timer | Other charges or relaxation |
| --- | --- | --- |
| 1-1 | 1,500 / 400 or 3,000 / 400 | Add 360 transfer frames only in the first case |
| 1-2 | 2,300 / 0 | 542 intro and 48 exit |
| 3-1, 3-2, 3-3 | 2,400 / 400, 3,250 / 300, 2,320 / 300 | Ordinary flags |
| 3-4 | 2,150 / 0 | Entry 154 |
| 4-1, 4-2 | 2,800 / 400, 700 / 0 | Second and third arguments, 542 intro in 4-2 |
| 5-3, 5-4 | 2,300 / 300, 2,150 / 0 | Second and third arguments, no 5-4 entry charge |
| 7-1, 7-2, 7-3 | 2,300 / 400, 2,900 / 0, 3,500 / 300 | 542 intro in 7-2, allow running speed underwater |
| 7-4 | 3,200 / 0 | Entry 154 |
| 8-1, 8-2, 8-3 | 5,700 / 300, 3,200 / 400, 3,320 / 300 | Ordinary flags |
| 8-4 | 2,300 land and 960 swim / 0 | First and third arguments, 154 entry and 680 transfers |

For example the 8-1 bonus pipe is near X = 1664, the return near
1848 and the pole near 6016. Even omitting movement in the coin
room leaves about 1,624 + 4,152 pixels on the surface. In 8-4 use
unwrapped progress through the first room's loop-back. The 680 is
four changes at 48 + 122. The final side pipe can cost more.
A shortcut that skips such a room motivates the independent second
argument. The two movies exercise neither World 3 nor World 7.


## What remains on 1 → 4 → 8

The global theorem accepts either of two projections for Worlds
1 → 4 → 8. In the [clock projection](last-input.md#why-the-earliest-schedule-selects-range-17)
the enabled ticks and missed rotations are accounted for separately.
`AnyPercent.tied_intervals` proves that a run at or below 17,865
frames must match all eight pairs through 8-4 control and take
exactly 2,644 frames in the five castle rooms. This projection
uses the wall, roof and rebound proofs directly. It needs no
separate 1-2 surface witness or second 8-2 finish witness. It
uses the [screen task and timer model](intro.md) to derive the
card timing and both 542-frame pipe intros.

The other projection, `Direct`, models eight elapsed intervals.
A flag exit can use the first
eligible load and carry excess delay into the next interval. The
card rule advances the enabled clock to phase 1 with a 21-frame
period, allowing additional elapsed time. It assumes phase 19 at
ordinary flag loads, three mandatory lost frames from the 1-2 intro
to 4-1 control, four from the 4-2 intro to 8-1 control and one on
a normal level card. Extra stalls must be removable without losing
the projected inequalities. Routes that change the number or type
of loads must separately justify this projection.

| Interval | Reference frames | Result in the model |
| --- | ---: | --- |
| Boot to 1-2 load | 1,942 | [NormalRoute](normal-route.md) minimum |
| 1-2 load to 4-1 control | 2,037 | Earlier bus needs at most 1,272 movement ticks |
| 4-1 control to 4-2 load | 2,061 | Minimum |
| 4-2 load to 8-1 control | 1,891 | Earlier bus needs at most 1,051 combined movement ticks |
| 8-1 control to 8-2 control | 3,046 | Minimum including card |
| 8-2 control to 8-3 control | 2,143 | Minimum with the rebound assumptions |
| 8-3 control to 8-4 control | 2,101 | Minimum including card |
| 8-4 control to axe | 2,644 | Unquantised |

With the rebound assumptions, `remaining_budget` charges 11,293
frames. To improve, the two warp legs and 8-4 must together take
at most 6,571. The reference takes 6,572. Theorem `earlier` locates
the three remaining cases. The assumptions include enemy source
coverage and the absence of unmodelled ways of skipping the walk.

In the weaker model, `joint` charges 9,150 frames for the four bounded intervals.
The other four must total at most 8,714 to improve, even if the
runner deliberately loses time in a level to set up later gains.
`shortlist` proves at least one remaining deadline must be beaten
or met. The deadlines are necessary, possibly incompatible. No
independence of segment optima is assumed.

* In 1-2 charge 542 frames before control and 48 after warp entry.
  The coin detour needs at least 2,550 pixels outside the coin
  room and 263 transfer ticks. This alone exceeds 1,272. Direct
  travel to the warp pipes remains open.
* In 4-2 use two down pipes, the 27-frame warp zone entrance and
  the same intro. The reference uses 588 + 476 movement ticks.
  The [vine comparison](four-two.md#the-vine) refunds the full
  intermediate transfer before applying the same bus schedule.
* In 8-2 the finish after the grab must take at most 96 ticks.
  A bonus detour loses even if the door costs zero. The one-tick
  finish is the important exception to ordinary castle geometry.
  `earlyBullet` changes only this segment, granting a grab on tick
  1,476 and the door one tick later. It catches the previous bus.
  This is a counterexample to **time optimality in the relaxation**.
  It supplies no enemy trajectory, collision alignment or input movie.
  The stronger theorem `rejects_early` excludes this particular
  8-2 split. Other ways of saving 21 frames remain open.
* In 8-4 even one tick matters. The direct model currently leaves
  that interval free. The first world-order proof uses only its
  coarse movement and transfer bounds.

### The 1-2 turnaround

[Turn](../Speedrun/Turn.lean) starts at a checkpoint t ticks after
control with position X in subpixels, at most 2,800 pixels. Let L
be a lower bound in whole pixels on how far ahead of scroll 2816
Mario must turn. Require L ≥ 112. In the samples we use Mario's
integer X minus the left screen coordinate at the checkpoint.
This is a hypothesis about a later position, so a way to scroll
with a smaller lead matters.

Require a change from nonnegative to negative velocity at or past
2816 + L pixels, followed by reaching X below 2861 pixels for the
World 4 pipe. Intermediate changes of direction are allowed.
The movement assumptions are explicit in `Motion`. Position changes
by 16 times the signed high speed byte per tick, capped at 640
subpixels either way. Permit braking by 456 packed velocity units,
a walking clamp to speed byte 24 and an immediate skid reset below
11. Leftward acceleration from rest or negative speed is at most
456. A collision that bypasses these inequalities needs separate
treatment.

Counting backwards for nine steps before reversal costs at least
3,232 subpixels relative to full speed. The first 21 return steps
cost at least 6,688 more. Thus an earlier bus requires

```
640 t + 512 L − X < 94,784.
```

Each extra pixel of lead costs two pixels of travel. At tick 1,160
HappyLee has X = 712,944 and L = 128, giving 94,992. Maru has
X = 710,192 and L = 124, giving 95,696. Neither can save a bus
from that checkpoint under these assumptions.

[Tunnel](../Speedrun/Tunnel.lean) assumes either the coin detour
or some checkpoint with the stated geometry, motion and a value
at least 94,784. Under this **additional prefix assumption** the
minimum is 1,273 movement ticks and 2,037 frames to 4-1 control.
An optimistic synthetic skid from HappyLee's checkpoint attains
both bounds in the relaxation. It uses seven fewer ticks than
the movie. Lean does not establish that a controller can do this.
With this assumption and 8-2 coverage, `Turn.remaining` leaves at
most 4,534 frames for 4-2 and 8-4 combined to beat the reference.
The [newer proof](wall.md) derives a weaker penalty from local
movement bounds and recovers the difference at the reversal.
Coverage of all possible clips remains open.

### Why the other flag stages close

[FlagStages](../Speedrun/FlagStages.lean) reuses the standing-start
[Dash](dash.md) bound and the phase-one exit clock. On the surface
4-1 and 8-1 require X at least 3584 and 6000 respectively, measured
before any pole snap. Ordinary immediate dismounts use the small
castle history bound of 125 ticks. A slide plus dismount costs at
least 132. The alternative pipe cases charge 3,000 or 5,700 pixels
of travel, 263 enabled transfer ticks and allow two extra timer
drops. A preliminary 2,900-pixel bound in 4-1 did not suffice for
this transfer estimate. Its two exterior distances are approximately
2112 − 40 and 3584 − 2616. The proof assumes 3,000 of those 3,040
pixels survive contact offsets. [FlagWitness](../Speedrun/FlagWitness.lean)
constructs attaining paths in the movement relaxation.

[Hammer](../Speedrun/Hammer.lean) uses 8-3's longer castle walk.
A high grab requires reaching X = 3414, at least 61 slide ticks,
25 ticks for the side changes and 119 pixels at walking speed.
A low grab uses the 1-1 rising collision rules translated to this
pole. Within three pixels of the base the launch must have at most
zero integer rightward speed. The rising grab therefore requires
reaching X = 3414 before the last two or three ticks. It takes at
least 1,369 ticks to grab and 146 to reach the door. The proof
assumes the ordinary uninterrupted timer and at least 20 extra
ticks for fireworks at 243. It leaves alternative dismounts and
ways to suppress or alter the countdown outside its scope.

Lean checks two attaining 8-3 projections. HappyLee reaches the pole
after 1,367 ticks and uses 173 more to the door. Maru takes 1,393
and 147. Both reach the door on frame 14,660. The projections use
relaxed prefixes. The low-grab witness checks the last three movement
updates against Maru's observed positions and velocity constraints.

## Reproduction

Use the [pinned QuickNES core and movies](../tools/README.md).
The scripts print individual observations and leave ROMs and inputs
local. Supply the two FM2 files in HappyLee, Maru order.

```sh
nice ionice -c 3 lake build --quiet
nice ionice -c 3 uv run --no-project tools/check_turn.py \
  "$core" "$rom" "$happy" "$maru" > /tmp/turn.txt
nice ionice -c 3 uv run --no-project tools/world_splits.py \
  "$core" "$rom" "$happy" "$maru" > /tmp/world-splits.txt
nice ionice -c 3 uv run --no-project tools/flag_samples.py \
  "$core" "$rom" "$happy" "$maru" > /tmp/flags.txt
nice ionice -c 3 lake env lean --run tools/dash.lean --flags /tmp/flags.txt
nice ionice -c 3 uv run --no-project tools/hammer_clock.py \
  "$core" "$rom" "$happy" "$maru" > /tmp/hammer-clock.txt
```

| Movie | 4-1 load | 4-1 control | 8-1 load | 8-1 control | Axe |
| --- | ---: | ---: | ---: | ---: | ---: |
| HappyLee | 3,812 | 3,979 | 7,769 | 7,931 | 17,865 |
| Maru | 3,815 | 3,979 | 7,772 | 7,931 | 17,879 |

For the turnaround, replay from power-on and check each World 4
pipe entry by tick 1,340. Pair seeds 0–63 on both movies. Replace
one to five inputs starting at ticks 1,190–1,279. Including the
originals, 15/65 HappyLee trials entered on tick 1,280 and 23/65
Maru trials on tick 1,283. The other 92 missed the horizon. All
38 exits satisfied the projection. Increasing the initial lead by
one pixel or the next X by one subpixel on HappyLee's trace gave
the expected camera and motion failures respectively. These suffix
edits test neither new wall clips nor the prefix assumption.

Check each projected movement step against `Dash.Step`. Use the
minimum required X at contact in place of the forced animation
position. For 4-1 and 8-1 also replace the first 32 controlled inputs
with generated masks, excluding Start and Select. Each stage uses
seeds 0–31 from HappyLee's entry and 32–63 from Maru's, adding the
control frame to the seed. The 17,560 steps include 4,096 generated
ones. No mismatch occurred. Changing the first 4-1 step to a gain
of 641 subpixels caused exactly one rejection. Prefixes overlap.
The check covers the sampled movement constraints. Other stage
hypotheses remain open.

On both 8-3 entries, compare the original RAM with setting the last
timer digit to 2, 3 or 4 immediately after grabbing the pole. A
delay below 20 at 243 would contradict the assumed fireworks cost.
The observed extra delays beyond conversion and flag raising were
0, 65 and 0 on each entry. Original 244 and 242 had zero extra delay.
The controls are synthetic RAM edits, not controller solutions.
