# The NTSC 4-2 warp to World 8

[FourTwo.lean](../Speedrun/FourTwo.lean) proves that the two movement
intervals together require at least **1,052 ticks** in this model.
The preceding bus requires at most 1,051. Thus the reference cost of
1,891 frames from the 4-2 intro load to 8-1 control is optimal for
these routes. The proof gives up to twelve ticks of improvement over
HappyLee's 588 + 476, all absorbed by the card.

The model covers sequences of camera freezes followed by a
down pipe to the warp room and a fall past the end of its roof.
It also allows a late warp from the underground room as described
below, along with two projections of the [vine route](#the-vine).
Other camera manipulations, roof clips and changes to the load
sequence could fall outside these cases.
For background on the geometry, see the [warp tables and area
parser](https://github.com/mrwatts88/smb1-tas/blob/main/docs/warp-model.md).

## Could the underground warp go straight to World 8?

The [room checks](warp-gate.md#which-warps-can-change-the-world)
allow the invisible warp trigger to activate after the underground
text writes 5. The game stores this trigger in an enemy slot.
Activation increments the control byte to 6, which can select
World 8. We give the player any pipe position for this argument.
The text command is
in column 230, so the parser needs at least 3,328 pixels of scroll.
Assuming a page-zero start and net travel at the ordinary cap for
all but 40 of those pixels, this takes at least 1,316 ticks. Even
refunding the intermediate 48 + 27 transfer ticks charged in the
usual card calculation leaves 1,241 ticks. The preceding bus needs
at most 1,051. [FourTwo.lower](../Speedrun/FourTwo.lean) includes
this branch. Re-entry on a later page needs separate travel
accounting if the net distance assumption fails.

## Main room

A fast arrival at the pipe can lead to the wrong room. The camera
must stay far enough back to avoid parsing the next destination.
We can now charge a sequence of collisions using the lead required
at entry. The original two slowdown tests remain sufficient on their
own as well.

[Offsets.lean](../Speedrun/Offsets.lean) counts lost displacement
relative to 640 subpixels per tick. Start at or behind X = 40 and
reach at least X = 1348. During the first 34 falling updates grant
packed speed 304 on the first tick and a gain of 152 per subsequent
tick. Immediately allow gains of 456 after that. Charge this envelope
only through tick 50. Over the final six ticks assume a braking
envelope ending at packed speed 4095, allowing 456 more per tick
backwards. The last update then gains less than one pixel. Those
conditions bound displacement, including any collision pushes.

### Exact opening in the frame model

[Drop.optimal](../Speedrun/Drop50.lean) proves the farthest
possible position after 50 moves is **X = 93.0625** (23,824
subpixels). Start at or behind X = 40, stationary, facing Right
with movement direction and running flag zero. The proof assumes
50 unobstructed horizontal updates in `Accel.Frame`, including
34 initial air updates. It allows arbitrary pad choices, the
grounded Down filter and either air or ground movement after the
fall. The upper bound uses no movie data.

[Drop34](../Speedrun/Drop34.lean) derives the falling speed bound,
including reversal from negative velocities. After 34 moves the
packed speed is at most 5,320, facing is still Right and the
running flag is clear. [DropFrontier](../Speedrun/DropFrontier.lean)
keeps a list of upper bounds on velocity and displacement for
each facing class. For instance, after three more moves the two
right-facing bounds are (6,156, 1,088) and (6,232, 1,072). The
largest speed comes with 16 fewer subpixels. Lean checks that
every allowed successor is covered by a bound in the next row.
By move 47 the gain since landing is at most 5,952 subpixels.
The last three moves can each advance at most 640.

The first 50 moves therefore lose at least 18,416 subpixels.
`Drop.witness` attains that loss using the control sequence in
`Drop.controls`. `Opening.window` also proves the displacement
window used by the original main-room model.

### How far can the camera go?

[PipeWindow](../Speedrun/PipeWindow.lean) models the first crossing
of pixel 1,216 with at most three pixels of scroll per update.
The [local ROM proof](../tools/warp-gate.lean.in) starts the enemy
parser at $C144 with the underground pointer $A105, cursor 15, enemy
page 5, World 4, destination (47, 0) and the inclusive right edge
255 pixels ahead of the camera. Other RAM and incoming registers
apart from the slot are arbitrary. For every slot from 0 to 5,
Lean checks both outcomes.

* At 1,216 the CPU reaches $C216 with the destination unchanged.
* At 1,217, 1,218 or 1,219 the CPU reaches $C24D with destination
  (66, 8). The record is at 1,520. At 1,217 the right edge plus
  48 first reaches that position.

The theorem `pipeBuild` links this to the movement proof. It assumes
that a first crossing gets a parser call on that record in time and
that the destination cannot subsequently be restored. In particular
a delayed cursor or all slots being busy could invalidate the model.
A retained destination then implies an origin of at most 1,216.
Entry at X ≥ 1,348 needs a lead of at least **132 whole pixels**.

### Paying for camera lead

Start with at most 112 pixels of lead after the opening. Between
episodes and during braking, allow the lead to recover to 112 or
retain its previous value, whichever is greater. An impact advances
at most 1.5 pixels and loses one pixel of lead. Allow k ≥ 1 updates
gaining at most k pixels in total, then up to 15 recovery moves
before scrolling resumes. The model bounds the net gain in lead
using the difference of the two whole-pixel positions from just
after impact through recovery move 15. It allows the camera to
stay still over that entire interval.

The following recovery envelopes are assumptions on displacement.
The speed bounds apply cumulatively from the end of the pushes.

* For k ≤ 6, grant speed 255 plus 456 per update for 21 updates.
  The first 15 add at most 13.8125 pixels, worth at most 14 whole
  pixels of lead. Even six pushes give at most 19 net pixels after
  the impact. The episode costs at least 7,328 subpixels.
* For any k, grant speed 304 plus 304 per update for 33 updates.
  The first 15 add at most 9.5625 pixels. To gain 20 whole pixels
  in one episode needs at least eleven pushes. Those cost at least
  4,224 subpixels, the impact 256 and recovery 10,080.

`Lead.cost` allows any number of disjoint episodes. Two cost at
least 14,656 subpixels and a single sufficient episode costs at
least **14,560**. This leaves a 336-subpixel shortfall at tick 576.
The new 577-tick witness uses eleven pushes from ticks 202 to 212.
The local movement argument below extends coverage to longer
contacts. Overlapping recovery intervals remain outside that proof.

### Why the seventh push matters

`FourTwo.seven_pushes` changes just the fast recovery limit from
six to seven. Lean then admits a 569-tick main room. The impact
on tick 201 costs 256 subpixels, the next seven moves advance a
pixel each and recovery costs 6,688. The fractional position after
impact lets 13.8125 pixels of recovery count as 14 whole pixels
of lead. Pairing this with the 475-tick roof witness admits 1,870
frames on the card, **21 earlier**. This is a counterexample to
the relaxed movement bound. Controller feasibility, collision
geometry and reaching the rest of the route remain open.

### An earlier card in the relaxation

[OpenFourExample](../Speedrun/OpenFourExample.lean) meets the
earlier card even with the opening and recovery bounds. The full
[route calculation](warps.md#how-much-depends-on-the-4-2-contact-proof)
gives an axe at 17,844. This is a test of the assumptions.

* Follow the optimal horizontal drop through update 50. Supply
  grounded Right+B through 199. Insert an impact at 200 ending
  at X = 119,536 subpixels and eight successive one-pixel pushes.
* At 208 prescribe X = 121,584, speed byte zero, force 100,
  facing 3, movement direction 2 and a set running flag. The
  prescribed state is independent of the impact. Take fourteen
  air movements with Right and then grounded Right+B. At 223 the
  position is 124,688, giving 487 − 466 = 21 whole pixels since
  impact. Lean checks the recovery inequalities for all 360
  updates through 568.
* Brake with both directions, four Left updates and Down. This
  leaves 345,312 subpixels at update 574 with packed speed 4,064.
  With 475 roof updates the movement total is 1,049.

The projection fails a local test on **update 201**. Under the
[approach assumptions](../Speedrun/WallApproach.lean) the most
Mario can advance there is 32 subpixels. The example needs 256.
The horizontal model also takes the ground and air schedule as
input. It does not establish a vertical trajectory or controller
sequence through the wall.

A separate failure at **update 574** is independent of those
pushes. `OpenFourExample.failsPipe` computes X = 345,072 at 573,
16 subpixels short of pixel 1,348. The last movement crosses the
pixel. The recovery supplied only 21 whole pixels, so the camera
must already be at 1,216 on entry. Even the first vertical call
would scroll it to 1,217 under the
[cartridge conditions](#deriving-the-scroll-increment-from-the-cartridge).
The synthetic example therefore cannot supply that trace.

### Charging the approach to the first solid column

After impact assume packed speed at most 255. For up to six
moves starting below X = 468, link the horizontal calls by speed
or supply the forward foot observation in `ColumnPush`. Assume the
drift cap of one pixel per update. Any such foot correction has to
end at or beyond 469, so it cannot start below 468. Ordinary
acceleration permits gains of at most 32, 192, 320, 464 and 640
subpixels through moves 1, 3, 4, 5 and 6 respectively.

Let h be whole pixels past 1,348 at pipe entry. The opening and
pipe budget then give these bounds on the same contact.

| X after impact strictly below | Minimum drift loss | Minimum drift ticks | Earliest main-room finish |
| --- | ---: | ---: | ---: |
| 468 | 224 | 9 + h | 573 + h |
| 467 + 64/256 | 704 | 10 + h | 574 + h |
| 466 + 48/256 | 896 | 11 + h | 575 + h |

Any impact by update 200 is below the second threshold from the
opening loss alone. The coverage condition matters here. A forward
side correction is a separate case. The [linked replay
proof](warps.md#from-a-controller-state-to-a-recorded-wall-event)
derives the six moves from the drift, with local geometry required
only for advancing pushes. It handles both foot and side paths.

The independent check uses the QuickNES frame 6783 map and calls
the NTSC background routine in py65. It tests X = 461–468, all
44 advancing heights, both directions, speed byte zero, vertical
speed bytes 0, 1 and 4, and both coin states.

```sh
nice ionice -c 3 uv run tools/check_coast_side.py --approach "$core" "$rom" "$maru" > /tmp/approach.txt
```

An initial check for any forward push before 468 failed at X = 461,
Y = 120. Logging the transfer site identified a side collision.
Two complete runs gave identical rows. Of 4,224 cases, 132 pushed
forward through the side at 461 and 231 through the feet at 468.
At 466 all 528 gave zero correction. A
[deeper landing](warps.md#can-the-floor-push-mario-before-pixel-468)
at Y = 181 can give a push at 466. These artificial states are
local tests only. The private `--walls` proof checks
`rejectEightExample` and `approachDeadlines`.

### How late can the first forward push come?

[PushWindow](../Speedrun/PushWindow.lean) connects a forward change
at `$df4b` to the preceding dry movement call. The link assumes
velocity survives between the calls and there is no wrap past the
left edge. A push requires a non-positive speed byte. The greatest
packed speed with byte zero is 255, and braking removes at most
456 units. Thus the incoming packed speed is at most 711. This
argument needs a separate case if animation resets the speed.

[ShortPush](../Speedrun/ShortPush.lean) applies this to an impact
at X in [466,469), with packed speed at most 255. Assume ordinary
movement calls up to the first push and at most one pixel of
progress per update throughout the drift. The last ordinary move
can contribute only 32 subpixels. Even granting a full pixel on
every update from the first push through release, a window of at
most seven updates leaves X below 477 at the competitive deadline.
For descending probes less than eleven pixels apart, assume an
initially non-negative vertical velocity and at least 96 subpixels
per update of acceleration up to a speed of 1,024. Under the other
contact and recovery assumptions, `remainingDescent` shows that
escaping this exclusion requires eight or nine updates, gravity
below 135 and initial vertical speed at most 114. Nine updates
require gravity at most 100, initial speed at most 15 and at least
10½ pixels of descent.

The global exclusion also requires the opening and contender
bounds, a room of at most 576 updates, a 24-update recovery trace,
calls 15–19 and a covered top or foot contact on recovery move
two. Whether every competitive path satisfies one of the covered
cases remains open.

```sh
nice ionice -c 3 uv run tools/check_push_entry.py "$rom" > /tmp/push-entry.txt
nice ionice -c 3 uv run tools/prove_accel.py --rising "$rom"
```

The py65 check prescribes airborne movement to the right with speed
byte 2, all 256 fractions, both facings, all 16 command and mask
pairs, three saved-speed and timer settings, and a forward wall
selector. Two processes produced identical rows. Of 24,576 cases,
3,264 pushed forward. The highest successful packed speeds were
559, 671 and 711 for braking amounts 304, 416 and 456 respectively.
None of the 5,376 cases above 711 pushed. These are isolated routine
calls with prescribed contact, so reachability remains separate.

### What if the second recovery move meets the wall?

[EntryCrossing](../Speedrun/EntryCrossing.lean) checks the last
crossing of pixel 469. Reaching 477 from below 469 requires another
advance at least eight updates after that crossing, assuming the
one-pixel cap. An ordinary movement call making positive progress
needs a positive speed byte on exit. The foot routine at 469 rules
that out under `FootLayout` and `FootRun`, with the same exit
position and velocity. The private `--rising` proof checks all 44
probe heights at 469. The bottom band needs the coin cleared. A
separate argument handles a continued fall or two descending probes
in the same row under the stated gravity and launch assumptions.
This exclusion uses a covered top or foot contact on recovery move
two and a 21-move recovery trace.

[SecondFoot](../Speedrun/SecondFoot.lean) handles a foot contact on
that recovery move even when the crossing is unknown. For impacts
in [466,469), a reset on move two leaves at most 2,528 subpixels of
travel over the next thirteen moves. The first two can add only 32.
Gaining the required 21 whole camera pixels therefore requires at
least eleven whole pixels between impact and release.

For gains of eleven or more, extend the recovery trace to 26 moves
and check five late movement calls after the reset. The 576-update
room budget forces exactly eleven drift updates and at most 192
subpixels of lost progress relative to one pixel per update. Impact
must occur on update 199 or 200. A single ordinary movement from a
cleared speed byte loses at least 224 under the per-update cap.

With that cap and `Approach`, the first move rules out 199. Impact
on update 200 must leave X at least 120,016 subpixels on update 201.
Release must be at 212. The total drift loss can now be at most 47,
so **each of the eleven moves gains at least 209 subpixels**.

The first nine start in pixels 468–476. If these rapid advances
are descending probes at offsets 5–15 in one uninterrupted jump
from Y ≤ 185, `noNineProbes` rules them out. The proof works for
all three jump classes, holds of 1–32 updates and arbitrary delay.
It uses the integer vertical step bound to prevent skipping all
five landing offsets. The resulting obstruction is part of
`classifiedMinimum`. The next argument covers side
probes and relaxes the jump assumptions.

```sh
nice ionice -c 3 uv run tools/check_nine_probes.py "$rom" > /tmp/nine-probes.txt
```

The independent check invokes the cartridge's vertical movement
routine at `$bf4d` with prescribed gravity. It compares packed Y
and velocity on the first 64 updates of all 6,912 combinations of
class, hold and launch pixel 116–187. Two processes produced
identical output. All 442,368 updates agreed. For the 6,720
launches through 185 the longest streak was eight, achieved 104
times. The two nine-probe controls at 186 and 187 matched the
[vertical examples](#which-side-of-x--478). This checks vertical
arithmetic independently of collision detection and input selection.

### Ten rapid advances without a prescribed jump

[RapidWindow](../Speedrun/RapidWindow.lean) works from the reset
itself. Either provide the second foot contact above, or show packed
velocity at most 255 after recovery move two with impact in pixels
463–468. Both use a 21-move recovery trace, extended to 26 with
five late movement calls if drift gained eleven whole pixels.
The room, opening and contender conditions still apply.

`SecondSlow.price` forces eleven drift updates with total loss at
most 192 subpixels. Under the one-pixel cap even the worst update
must gain at least 64. The local exclusion only needs 33, so it
applies without `Approach`. Consider the first ten updates.

* Ordinary motion from a cleared speed byte gains at most 32.
* A positive side correction is exactly one pixel, so its probe
  must be in pixels 462–477. For small-player heights 72–183 the
  two left probes pass on the cleared column. The right iteration
  cannot push forwards. This requires the side map in `sideColumn`,
  including the cleared coin cell from Y = 168, and the link to
  the wall routine. The side height may differ from the foot height.
* For a foot correction, the sign check at `$DD20` requires a
  non-negative vertical velocity. [RapidGate](../Speedrun/RapidGate.lean)
  checks the foot probe suffix at `$E421` with saved selector zero,
  checks the branch at `$DD37` and requires the offset byte to
  survive between the two. The direct path below proves this link.
  Each probe must be at offset 5–15 in its row.

[TenProbes](../Speedrun/TenProbes.lean) rules out ten such foot
probes. A six- or seven-pixel step could skip offsets 0–4. That
requires speed above 1,280 and a starting position close to the
row end. If the skip occurs after three prior steps in the row,
the speed needed on those steps already uses more than the eleven
available pixels. For an earlier skip, the skip and the next three
moves together travel at least 4,096 but less than 5,376 subpixels.
The final probe therefore lands in offsets 0–4 of the following row.

This version uses foot Y below 207 pixels and gravity 96–144.
It asks for an incoming speed of at most 1,407 or in 1,536–1,551
at each of the first nine probes.

[VaryingProbes](../Speedrun/VaryingProbes.lean) only needs a speed
check at the first probe. The speed clamp tests the fractional
byte, which can wrap before the clamp takes effect. The first
speed may be at most 1,407 or in 1,536–1,551 with a rate above
128. In the upper interval the next speed must be 1,024.
`DryHistory.bounds` derives these conditions from the jump
history described below. Each subsequent gravity call may use
any rate in 96–144 independently. There is no launch height,
age or hold-length condition.

The key bound holds until the first row crossing. If the speed
has just risen above 1,407 without clamping, it is at least
1,536. The preceding move then covered at least 1,392 subpixels,
leaving at most 1,424 to the row edge. The next move crosses it.
This bounds the crossing speed by 1,551. The next two speeds
can reach 1,663 and 1,807, so the old per-probe bound would be
too strong. By the third move counting the crossing, the probe
must still be below the next row boundary or hit offsets 0–4.
In the former case a clamp has already occurred and the fourth
move must land in offsets 0–4. `RapidSeries.blocked` applies this
argument to the linked gravity calls in the global classification.

The first rate matters. [FallWitness](../Speedrun/FallWitness.lean)
checks nine synthetic calls starting at packed Y = 18,928 with
speed 1,551. Using rates 112, 144, 112, 144, 112, 144, 112, 96,
96 keeps all ten positions in the band. With first rate 144
the third position has offset 1,023, outside the band. The
first sequence violates `FallRange` on entry. No launch or
horizontal route to that state is known.

```sh
nice ionice -c 3 uv run tools/check_fall_rates.py "$rom" > /tmp/rates.csv
nice ionice -c 3 uv run tools/check_fall_rates.py --seed 20261213 "$rom" > /tmp/rates2.csv
```

Both py65 runs reproduced the witness and control. Each checked
all 401,408 pairs of speeds 0–8,191 and rates 96–144 at one
random height per pair, with random initial RAM per speed.
All returned positions and velocities matched the clamp model.

### How far down the screen can ten probes start?

[ProbeHeight](../Speedrun/ProbeHeight.lean) proves an exact
upper bound of 35,348 subpixels, just over pixel 138, on the
first packed Y. The direct search uses an initial downward speed
of at most 4,095 and nine updates using rates 96, 112 or 144
independently. The page argument below removes this speed cap.
It needs no speed history before the first probe. The earlier
variable-rate proof remains available for starts higher up the
screen when the initial speed satisfies its narrower bound.

The kernel checks a backwards search. One bit represents each
possible Y from pixel 128 onwards. Lower starts already meet
the upper bound. For each speed, form the union of the three
successor sets, shift right by that speed and intersect with the
permitted probe heights. `Heights.suffix` proves by induction
that this retains every eligible sequence. `Heights.checked`
checks all 4,096 initial speeds. The first implementation left
the speed additions unevaluated, consuming over 10 GB in a
partial check. Reducing each speed to a numeral lets the kernel
reuse the result for identical suffixes.

`Integrate.descendExact` derives the exact clamp from the gravity
routine. `Heights.ofCalls` bounds each incoming speed by the
initial cap plus 144 per elapsed move, inside the verified range
through 8,191. `RapidSeries.blocked` now accepts this alternative
through `SeriesEntry`. Each rate can be given directly or derived
from the dry launch table and descending force selector with
the stored fall byte linked between them. The ROM-backed
`heightWindow` and `heightBoundary` checks use `--rising` below.

The script below considers every packed initial height below pixel 207,
every non-negative initial speed through the specified cap and
all nine-step sequences of the indicated rates. Every probe
must remain below 207 numerically and in offsets 5–15.

```sh
nice ionice -c 3 uv run tools/check_probe_height.py --wrap "$rom" > /tmp/extrema.csv
```

| Rates | Speed cap | Maximum initial packed Y | Initial speed in replay |
|---|---:|---:|---:|
| 96, 112, 144 | 1,551 | 35,348 | 1,515 |
| 96, 112, 144 | 2,047 | 35,348 | 1,515 |
| 96, 112, 144 | 4,095 | 35,348 | 1,515 |
| 96–144 | 1,551 | 35,350 | 1,513 |
| 96–144 | 2,047 | 39,134 | 1,760 |

Backward propagation stores a bit per feasible height at each
speed. Forward propagation with the same clamp rule confirms
each bound and rejects a start even one subpixel further down.
py65 reproduced all five extremal paths with externally selected
rates. The last one uses rate 113 after a clamp. The last two
rows remain exploratory. For the three dry rates, Lean checks
the extremal path in `FallWitness.Boundary.attained`. Attainment
concerns the vertical projection alone. It leaves the initial
state, horizontal motion and actual tile contacts to justify.

The optional `--wrap` control searches all 32,768 non-negative
signed speeds at the three dry rates. Without wraparound the
maximum starting Y remains 35,348. Allowing packed Y to wrap
modulo 65,536 gives a counterexample starting at 52,991 with
speed 15,903. py65 reproduced all nine gravity calls, wrapping
three times. The first speed exceeds 62 pixels per update and
is far outside the dry-jump invariant. This is an example of
why omitting the speed cap outright would be unsound in the
vertical projection. It supplies no way to obtain that speed
or keep the full collision path across page changes.

### Removing the speed cap with the vertical page check

[PageGate](../Speedrun/PageGate.lean) supplies an alternative
to the 4,095 cap in `SeriesEntry`. Gravity adds the fractional
carry to the pixel movement and stores the new vertical page
at `$BFF3`. Starting on a nonzero page, a downward wrap cannot
leave page 1 in `$B5`. The check at `$DC86` then returns before
the foot probes. The ROM-backed theorem `uncappedHeight` proves
the same bound of 35,348 without assuming an initial speed limit.

* For speeds below 8,192, a start below pixel 207 cannot wrap.
* For later faster movements, `PageGate.Step` links the returned
  page to a successful check and requires a nonzero input page.
* The first movement needs no page evidence. A wrap would require
  a speed above 49 pixels per update. [FirstWrap](../Speedrun/FirstWrap.lean)
  rules out that case. A clamp leaves too little speed to skip
  the next five forbidden offsets. Without a clamp, five further
  moves would exceed the allowed height before the tenth probe.
* Without any wrap, [HighProbes](../Speedrun/HighProbes.lean)
  excludes initial speeds of at least 4,096 for starts above
  the numerical bound. It checks every early clamp suffix and
  bounds the distance covered in the first five moves.

`PageHistory.linkedStep` derives the two page links. From the
preceding successful gate to the next gravity call it requires
a complete history of internal RAM stores. The cartridge audit
in `--gap` lists 20 possible direct write sites, including data
decoded as instructions. The history must exclude those sites,
use the bounds in [PageHistory](../Speedrun/PageHistory.lean)
for indexed writes and keep indirect destinations in
`$0500–$069F`. The post-movement prefix from `$B12E` to `$DC86`
uses `ToFeet.Path.preserve`, now including the page byte.
The proof still needs the trace coverage and vertical links.
It does not show that every collision follows these paths.

```sh
nice ionice -c 3 lake build
nice ionice -c 3 uv run tools/prove_accel.py --page-gate "$rom"
nice ionice -c 3 uv run tools/check_page_gate.py "$rom" > /tmp/page-gate.csv
nice ionice -c 3 uv run tools/check_wrap_window.py "$rom" > /tmp/wrap-window.txt
nice ionice -c 3 uv run tools/check_wrap_window.py --seed 20261213 "$rom" > /tmp/wrap-second.txt
```

The isolated py65 test covers all 32,768 non-negative speeds and
three rates at the four boundaries 52,991, 52,992, 65,535 and
65,536 before wrapping. It omits the impossible final boundary
at speed zero. Of 393,213 cases, 98,304 reached `$DC98`, 196,608
returned at the height check and 98,301 at the page check. Each
of the three synthetic wraps failed on page 2. Changing only
the returned page to 1 reopened all three.

The continuous test starts at saved input and runs the intervening
instructions. Each seed crosses all three wrapping updates with
256 input bytes, both airborne states and empty or solid tiles.
Each pair uses the same initial RAM and registers except for
the page. All 3,072 page-1 starts per seed returned before the
foot probes. All 3,072 page-0 starts reached `$DCF6` on page 1.
These are artificial input states, with each wrap tested separately.

The proof does require the stated collision paths and state links.
An intervening store that breaks a gravity link remains open.

```sh
nice ionice -c 3 uv run tools/check_rapid_window.py "$rom" > /tmp/rapid-window.txt
nice ionice -c 3 uv run tools/prove_accel.py --rising "$rom"
```

The synthetic py65 test uses no movie. All 1,792 cleared-column
cases passed both left probes. All 224 adjacent solid controls
reached the collision branch. All 256 height bytes agreed with
the offset and branch predictions.

For the skip test start at pixel 127 and use every fraction that
causes a six-pixel step, with constant gravity 96, 112 or 144.
The first version capped speed at 1,376. Of 13,968 trials, 616
exceeded that cap before clamping one update later. Extending the
proof to 1,407 covers all original trials. Two runs at starting
speeds 1,281–1,407 reproduced identical rows. Of 24,384 trials,
22,472 met the new bound and all reached landing offsets within
three further updates. The other 1,912 started at 1,392–1,407
with gravity 144 and reached 1,536–1,551 immediately. All reached
offset 3 on the fourth update. The extended invariant now covers
all 24,384 cases.

The extended test adds initial speeds 1,536–1,551 at Y = 126 and
127 with gravity 129 or 144 and all fractions that reach pixel 133
or beyond. All 7,952 additional six-pixel skips and 480 seven-pixel
skips passed the speed and displacement checks. All trials check
the arithmetic of four gravity calls independently of reachability.

### From launch to the first contact

`DryHistory` follows velocity and the fall byte from the dry launch
at `$B450` through any number of player gravity calls. Each call
must use the launch fall rate if its incoming velocity is
non-negative. During ascent any byte is permitted. Height can
change between calls. `Integrate.rebase` proves that changing the
height byte does not affect the returned velocity. This lets the
speed proof use a height safely away from wraparound.

`DryHistory.tight` proves an upper bound of 1,295. Starting at
or below 1,151, gravity can skip the clamp to reach 1,280–1,295
only if the rate exceeds 128. The next update with that same
rate clamps to 1,024. In particular the synthetic 1,551 start
above is impossible under this history. Once the first probe
is reached, even its first outgoing rate may differ from the
launch rate as long as it falls in 96–144.

[AirFeed](../Speedrun/AirFeed.lean) follows the dry path from
`$B33E` through dispatch, force selection, friction, horizontal
movement and the spring check. The dispatcher uses the saved
return address to select `$B376` for state 1 and `$B36D` for
state 2. State 2 always copies the fall byte. State 1 copies it
on descent. Horizontal motion preserves the four
vertical bytes and selected force for arbitrary input and speed
limits. Mode 11 overrides the force with 40. An active spring
with zero timer bypasses integration. `Air.Step` excludes mode
11 and requires execution to reach gravity. The model passes
only position, velocity and force to the player gravity routine,
which starts with X zero. `airborneWindow` can use these steps
for all nine updates between contacts. `DryHistory.air` can
extend the history before the first contact with the same code.
It derives the descending rate from the selector and accepts
either force choice on the way up.

The history still requires velocity continuity and an unchanged
fall rate across descending updates. The longer path below moves
the remaining link to the interval between wall return and the
next saved pad.

```sh
nice ionice -c 3 uv run tools/check_air_feed.py "$rom" > /tmp/air.txt
nice ionice -c 3 uv run tools/check_dry_history.py "$rom" > /tmp/dry.txt
```

Both py65 tests passed with their default seeds and seed 20261213
(`--seed 20261213`). Repeating the default seeds reproduced the
same rows. The first crosses all 256 horizontal input bytes with
four speeds, three rates, both movement states, two modes and
both timer and spring settings. Of 49,152 calls per seed, 36,864
reached gravity and 12,288 took the spring exit. The first
harness stopped at a shared RTS during horizontal movement.
The corrected harness checks the branch into that RTS. Clearing
py65's decimal flag explicitly left the original rows unchanged.

The second runs 768 jumps per seed, crossing all 256 saved
magnitudes with held, released and random button patterns. Each
jump runs for 64 updates, randomising height and horizontal input
before every update. All 49,152 updates per seed matched the
position and velocity arithmetic, preserved the fall byte and
met the tighter speed invariant. Both seeds reached 1,288.
There were 21 returns in the upper interval for the default
seed and 34 for seed 20261213, all at rate 144.

### From the saved pad to the next foot probes

[AirPad](../Speedrun/AirPad.lean) starts at `$B0E9` with an
arbitrary saved pad byte. For a dry player in movement state 1
or 2 with nonzero area type and engine mode other than 11, the
pad, crouch, jump and horizontal speed selectors preserve eight
bytes through `$B33E`. These are the movement state, engine mode,
swimming flag, fall rate and four vertical bytes. Even a fresh A
press cannot start another jump on this path. The dispatch and
gravity calls must run. A movement freeze or spring skip still
needs separate coverage.

[ToFeet](../Speedrun/ToFeet.lean) starts at the normal return
address `$B12E`. It checks the scroll handler, sprite coordinates,
bounding box and background logic up to `$DCF6`. Ordinary branches
may take either successor, and stores may write any value. The
sprite helpers need more precision because some indices would
overwrite vertical state. The instruction interpreter checks the
saved Y register across the off-screen calculation and the player
slot of the relative-coordinate routine. Three Lean controls
redirect a store, change the relative-coordinate index and reverse
the head-hit branch.

An upward head hit can change speed at `$DCF4`. The preceding foot
gate and gravity bounds force non-negative speed at the next head
probe. The branch at `$DCCD` then bypasses the write. The trace
allows early returns and prefixes inside calls. It proves
preservation conditional on the path, without proving that the
player reaches a foot contact.

`RapidCoverage.ofPad` supplies the global route classification
with these paths. `padWindow` links nine updates between ten
contacts on the supplied cartridge. The proof projects registers
and RAM at call boundaries and assumes
normal returns. It still needs the four vertical bytes to survive
from the wall return to the next saved pad, a permitted rate
at each update and coverage of the stated collision alternatives.
It does not check a full frame of enemy processing or interrupts.

```sh
nice ionice -c 3 uv run tools/check_air_pad.py "$rom" > /tmp/pad.txt
nice ionice -c 3 uv run tools/check_to_feet.py "$rom" > /tmp/to-feet.txt
nice ionice -c 3 uv run tools/check_pad_window.py "$rom" > /tmp/pad-window.txt
```

These synthetic py65 tests passed at their default seeds and
with `--seed 20261213`. Default-seed repeats reproduced the same
rows. The pad test covers all 256 saved bytes, prior A held or
released, both spring settings and both player sizes. Per seed
all 4,096 airborne cases preserved the projection and 256 of
2,048 grounded controls launched.

The post-movement test crosses all heights with five speeds,
empty, solid and coin tiles, scroll enabled or locked and both
sizes. All 12,288 non-negative cases per seed preserved vertical
state. Among 3,072 rising controls, 548 hit their heads and changed
the speed byte.

The continuous test runs from saved input through the collision
decision with no intermediate RAM edits. It crosses all saved pad
bytes, both airborne states, heights 112–127, three speed and
rate pairs and empty or solid tiles. Of 49,152 cases per seed,
24,576 entered the side loop. The default seed produced 16,922
direct wall returns and 7,654 landings. The second seed produced
16,885 and 7,691 respectively. All wall returns preserved the
predicted vertical bytes through `$B15D`.

### From the wall return to the next saved pad

[GapWrites](../Speedrun/GapWrites.lean) derives the vertical link
from a history of internal RAM writes. The protected bytes hold
position, velocity, fall rate, player state and the swimming flag.
`Gap.Writes.keep` allows arbitrary values at the other addresses.
`Gap.contacts` turns nine such links into the saved-pad paths
used by `RapidCoverage.ofPad`. On the supplied NTSC cartridge,
`gapWindow` rules out ten successive gains of at least 33 subpixels
ending in pixels 463–478 under these contact and write hypotheses.

The kernel checks the direct write audit over the PRG, including
overlapping decodes, data and RAM mirrors. A direct write to any
protected byte must start at one of 46 candidate addresses. The
caller must exclude those instructions during each gap, supply
the bounds in `Gap.object` and `Gap.indexed`, and place indirect
RAM destinations in `$0500–$069F`. Stack writes stay in page one.
The projection assumes documented instructions with a three-byte
decode window inside the PRG for non-stack stores. It still needs
a complete history, dry airborne state at return, the rate bounds
above and the stated collision paths. The audit does not establish
which paths enemy processing or interrupts can take.

For replay, use stock QuickNES as `$core` and a separate clean
checkout of [QuickNES_Core](https://github.com/libretro/QuickNES_Core)
at the same revision `26bb785c9deddb66a17717b21bb4e328f03ade32`
as `$src`. Run from the proof repository with the NTSC ROM and
Maru movie. The scripts print events to stdout and per-site
histograms to stderr.

```sh
nice ionice -c 3 lake build
nice ionice -c 3 uv run tools/prove_accel.py --gap "$rom"
nice ionice -c 3 uv run tools/prove_accel.py --rising "$rom"
nice ionice -c 3 git -C "$src" apply --unidiff-zero "$PWD/tools/quicknes-gap.patch"
nice ionice -c 3 make --directory="$src" --jobs=4
traced="$src/quicknes_libretro.so"
nice ionice -c 3 uv run tools/check_gap.py "$core" "$traced" "$rom" "$maru" > /tmp/gap.txt
nice ionice -c 3 uv run tools/check_gap.py --fresh "$core" "$traced" "$rom" "$maru" > /tmp/fresh.txt
nice ionice -c 3 uv run tools/check_gap.py --fresh --base 0xdcf60000 "$core" "$traced" "$rom" "$maru" > /tmp/hold.txt
nice ionice -c 3 uv run tools/check_gap.py --fresh --base 0xdd410000 "$core" "$traced" "$rom" "$maru" > /tmp/third.txt
nice ionice -c 3 uv run tools/check_gap.py --reverse "$core" "$traced" "$rom" "$maru" > /tmp/reverse.txt
```

All streams share the same 4-2 opening save. Each fresh batch
includes 64 generated approaches and 64 variations on Maru's
approach, with random input bursts starting on ticks 175–200.
The first fresh batch exposed missing bounds at `$C75D` and
`$C77A`. The revised proof allows slots 0–6 at bases `$16` and
`$0F`. Slot 7 at `$16` would reach player state. Lean checks each
observed index or indirect address interval, including its interior.

| Inputs | Streams | Completed gaps | Foot returns at X = 463–478 | Entry Y > 35,348 |
|---|---:|---:|---:|---:|
| Wall clock including Maru | 129 | 30,831 | 7 | 7 |
| Fresh | 128 | 30,592 | 33 | 26 |
| Second fresh seed range | 128 | 30,592 | 25 | 20 |
| Third fresh seed range | 128 | 30,592 | 38 | 36 |
| Reversals | 128 | 30,592 | 380 | 380 |

All 153,840 frame-end RAM images matched stock. No protected
write appeared between `$B15D` and the next `$B0E9` in 153,199
completed gaps. Of 483 target foot returns, 480 had rate 144.
Fresh seed 68 at tick 208 had rate 96, still 96 at the next pad.

The trace compares packed Y, speed and stored rate at foot entry
`$DCF6`, the branch at `$DD41` and return at `$B15D`. All agreed.
Of the target contacts, 469 met the height threshold, including
all 88 forward corrections. Speed never exceeded 1,112 at these
483 entries, so the earlier speed bound covered them too. These
counts concern individual entries, not entire ten-probe series.

From a successful page check at `$DC8C` to gravity at `$BF59`
on the following tick, all 91,708 observed intervals kept page 1
without a write to `$B5`. In table order the counts were 13,464,
18,752, 18,697, 18,651 and 22,144. The tracer detected stores to
the page at `$BFF3` outside these intervals in all five batches.

The first four batches only produced backward foot corrections.
For a positive control, the reversal batch switches wall-clock
seed 16 to each of 16 constant inputs on ticks 195–202. It
produced 60 forward corrections on tick 202 and 28 on tick 203.
Those 28 streams gained a pixel from the foot routine twice in
succession. These checks exercise the projection on specific
paths and leave universal execution coverage open.

### From both foot probes to the wall return

[FootEntry](../Speedrun/FootEntry.lean) starts at `$DCF6`. The branch
at `$DCFC` forces Y below 207. Both probes save zero on the stack,
so the suffix selects the low four bits of Y. The model carries
vertical position and speed across the two reads. It forgets the
tile, flags and general registers at some boundaries.

[FootRoute](../Speedrun/FootRoute.lean) follows the decoded control
flow from `$DD0A` to the direct wall call at `$DF4B`. Both outcomes
of ordinary branches are allowed and stores can write any byte.
The certificate checks that every path to the call passes both
gates and that no intervening store can change the offset or the
four vertical bytes. Helpers must return normally. Changing a
helper to store to `$04` or redirecting a jump around either gate
makes the certificate fail in three separate Lean controls.

`LinkedSeries.project` uses the vertical state at wall return for
the next gravity call. It still requires coverage of the movement
and collision paths and continuity between calls. It does not show
that a whole game takes those paths or rule out intervening changes
elsewhere in the frame.

```sh
nice ionice -c 3 uv run tools/prove_accel.py --foot-route "$rom"
nice ionice -c 3 uv run tools/check_foot_route.py "$rom" > /tmp/foot-trials.txt
```

Two py65 runs gave identical rows for all 48,960 synthetic cases.
At pixel 469, vary either tile through all 256 values with the
other fixed at zero or `$52`. Cross the 1,020 distinct pairs with
Y = 116, 117, 127, 128, speed high byte −1, 0, 4, two spring
states and both directions. All six exits occurred. All 4,216
direct calls preserved the vertical bytes through return and
moved one pixel in the expected direction. X at the wall routine
was 0, 1, 2 or 3 in 840, 3,064, 240 and 72 cases respectively.
`signIndex` and `depthIndex` check the two gate decisions for every
X register value. These fixtures check local behaviour independently
of any movie or reachability claim.

### Can ordinary rising motion replace a foot push?

[RisingGain](../Speedrun/RisingGain.lean) starts with the slow or
medium jump in [ImpactJump](../Speedrun/ImpactJump.lean). Use the
same leading motion call, linked airborne speed, one-pixel impact
correction and drift cap. The contact must gain at least 1,841
subpixels during drift. The camera needs 21 whole pixels, the
impact fraction can contribute at most 255 subpixels and the first
15 recovery moves supply at most 3,280.

Give Mario the fastest possible airborne acceleration from a reset
speed byte, starting with packed speed 255. Move one can reach 711
and later moves can gain 416 each. Allow a whole pixel every update
after the earliest possible descent (age 10 or 12). For each possible
age at impact, charge the approach and rising updates against 6,304
subpixels of loss and divide what remains by 384 for the number
of additional updates. Even giving the rising moves **16 extra
subpixels in total** misses the camera target. Thus an ordinary
sequence needs a forward correction before descent. No particular
controller sequence, launch Y or drift duration is prescribed.

[RisingSide](../Speedrun/RisingSide.lean) uses the gravity bytes at
launch and a linked vertical speed upper bound for at most eleven
updates. A foot transfer through `$dd20` cannot reach `$dd26` while
that speed is negative. A side correction after both left probes pass
would preserve direction 1 and could only leave X alone or reduce
it. This requires the supplied foot or side path for each forward
correction. It leaves unusual transfers and head impacts that break
the vertical bound open.

[RisingColumn](../Speedrun/RisingColumn.lean) locates the *first*
such correction. At least 768 subpixels of loss precede drift.
For k drift updates the shortfall from k full pixels is at most
both 256k − 1,841 and 5,536 − 384k. This bounds it by 975. For
impacts at pixels 466–468, even retreating as far as possible
leaves the raw position at least 462 + 49/256 pixels. The earlier
unassisted moves add at most 1,264 subpixels. The probe must be
at pixels 462–473. The positive side control at 461 lies outside.

`ClearRise` assumes the small-player side setup at Y = 72–183,
with column 29 clear at the relevant probes. The coin cell must be
clear only for Y ≥ 168. This geometry is needed only for potential
forward corrections in the specified rectangle. The proof does
not derive the map or the full movement projection from reset.

```sh
nice ionice -c 3 uv run tools/prove_accel.py --rising "$rom"
nice ionice -c 3 uv run tools/check_rising_column.py "$rom" > /tmp/rising-column.csv
```

The independent py65 test starts at `$dd5e` with seeded RAM and no
movie. All 1,344 clear cases reached the right iteration and all
1,344 matched solid controls reached contact. Each CSV row records
both outcomes. These are local routine tests with prescribed inputs.

### Deriving the rising height and checking the coin

[ArcCoverage](../Speedrun/RisingCoin.lean) is another way to
discharge the same global contact obligation. It replaces the
prescribed probe height with a launch from Y = 116–176 and
vertical calls up to each proposed forward correction. It also
admits the uncollected coin in column 29.

[PlayerGravity](../Speedrun/PlayerGravity.lean) follows the NTSC
player path at `$bf59`, after the spring check, with X register
zero, through the return at `$c046`. For incoming velocity from
−1,280 to −1 subpixels and position at least five pixels below
the top of the page, `Integrate.rise` proves the exact update

```text
Y' = Y + V
V' = V + G
```

The force G is an unsigned byte. The speed clamp cannot fire in
that range, even if the update itself makes V nonnegative.
[RisingForce](../Speedrun/RisingForce.lean) separately checks the
non-swimming selector from `$b376` to `$b3ac`. For arbitrary button
and height comparisons it either keeps the force or loads the fall
byte. `GravityFeed.arc` derives the force bound when the first call
uses the launch byte and subsequent selector calls carry these two
bytes forward. The more general `RiseArc` also accepts direct
evidence for any smaller nonnegative force.

[RiseArc.bounds](../Speedrun/RisingHeight.lean) uses the selector's
zero fractional Y and the slow or medium initial velocity of −1,024.
The index of the first post-impact probe is at least two, counting
launch as one. No more than eleven rising updates are required,
so the earliest possible probe height is bounded below by
116 − 11 × 4 = 72. The first two updates move up by at least
7⅞ pixels. The integer Y can be at most 168. Reaching 168 requires
a launch at 176, impact on the launch update and a correction on
the next update. From update three onward Y is strictly below 168.

Only Y = 168 needs the coin check. Across pixels 462–473, tile
`$c2` in `$67d` takes the left foot straight to `$de05`. The kernel
checks both the positive exit and the failure to reach the right
foot call at `$dd07`. Clearing the cell at pixel 466 allows that
call. Thus a side correction cannot use the coin as a solid tile
when the earlier foot probe observes the same cell and coin.

The remaining observations include the small-player probe setup,
six empty cells in column 29, a matching foot trace if the coin
is present, the 4-2 horizontal projection and uninterrupted
gravity calls. Traces are local to each proposed correction.
They do not establish continuous execution from power-on or cover
a head impact that replaces vertical velocity. The existing
`--rising` command checks the ROM contracts and `noArc`.

```sh
nice ionice -c 3 uv run tools/check_rising_gravity.py "$rom" > /tmp/arc-py65.csv
nice ionice -c 3 uv run tools/check_rising_inputs.py "$core" "$rom" > /tmp/rise-input.csv
```

The py65 sweep checks all 61 origins, nine slow and eleven medium
hold durations per origin, 12,322 updates in 1,220 synthetic
jumps and twelve paired coin and empty-cell cases. The initial
harness incorrectly applied the post-impact restriction to update
one, when a launch from 172 also reaches 168. It now checks that
case explicitly. All rows matched after the correction.

The QuickNES run uses controller input from power-on in 1-1.
It checks the shared launch and gravity assumptions in ordinary
play. It does not exercise the 4-2 wall. Both directions, three
run-up lengths and eleven hold durations give 66 runs, including
duplicate zero-run-up inputs. All 638 checked updates matched
across 33 slow, 22 medium and 11 fast launches. A second process
reproduced the CSV byte for byte with core SHA-256
`792d3bc910d6beb8a9ea310e08eb56f99b78de49acbaa66c0f0fe775f8fec25c`.

### Drawing the first wall from the NTSC cartridge

```sh
nice ionice -c 3 lake build Speedrun.WallMap
nice ionice -c 3 uv run tools/prove_wall_render.py "$rom"
```

`Draw.Layout` gives the initial contents of column 29. Start with
world index 3, area index 2, a cleared parser and three inactive
object slots. The Lean CPU selects the area at `$9c03`, reads the
header at `$9c22` and runs the draw and advance routines 30 times.
Each draw receives only the pointer, area type and parser fields.
It must write all 13 rows. Lean checks every row and the next
cursor against py65, including the active object of length zero
on the last column. The six cells from `$61d` through `$66d` at
stride 16 are empty and `$67d` holds the coin.

The py65 checks use continuous RAM with three initial patterns
(zero, all bits set and random seed 42), varying registers too.
The first Lean check failed at column 28 because the supplied
ROM ranges missed a lookup at `$bdf1`. Flipping its low bit in
a private py65 control changed only column 28. Including the
table resolved the mismatch.

`Draw.History.probes` supplies the earlier `ProbeMap` obligation
given this layout, the player registers and the matching foot
trace. The history starts with blank cells or the copied column and permits
clears anywhere and arbitrary writes outside the seven cells.
Applying it to a run still requires justifying the parser setup,
the projection between calls and the allowed changes to those
cells, including same-cell restores. A subsequent redraw can reuse the buffer.

### When is column 29 still in the buffer?

`Draw.Field` follows forward scrolling from column 24, counting
unspent credit and lost scroll separately. `FieldTo.gate` projects
the gate and task dispatch from `AreaWrites.Run`. A draw updates
only its own column. At 29 it must copy the concrete renderer
output. Clears and unrelated edits may occur at any time, and
restores can use a value from the same cell of another valid
history starting at clear or draw.

Each eight-task batch prepays 32 pixels and draws two columns.
The third batch pays at 96 pixels. If scroll exceeds 96 plus
unspent and lost credit, its second draw must already have
happened. The next alias is column 61 in batch 19, which costs
608 pixels. With at most 255 combined credits, the guaranteed
window starts at 352. `boundaries` checks a stalled task at
351 and an aliasing draw at 608 in the relaxed clock. The
`FieldTo.impact` argument reaches 352 using a contact-free lead
at most 112 and pre-impact pixel at least 464. It requires the
lead and the camera history to describe the same approach.

```sh
nice ionice -c 3 uv run tools/check_wall_clock.py "$core" "$rom" "$maru" > /tmp/wall-clock.csv
```

`Outstanding.noFieldArc` connects this clock to `globalContact`.
An earlier axe in the search model must evade `ArcUsing` with
`Draw.Observation`. In that version the camera origin can be up to
255 pixels behind the player at the side probe. At X of at least 462,
this gives scroll of at least 207. Allowing 110 pixels of unspent and lost credit
leaves 97, strictly above the third batch cost. This argument
does not require the pre-impact camera link. The original foot
link and uninterrupted jump assumptions remain. The private
`--rising` check specialises `noFieldArc` to the NTSC movement
code. The layout proof uses a separate partial read of the same
PRG, so the two local certificates can be checked independently.

`Service.bound` gives a per-frame way to check the 110-pixel cap.
Each batch buys eight tasks for 32 pixels. Charge scroll above
four pixels on frames that advance the task, and all scroll on
stalls unless the parser is idle with less than 32 available.
The remainder plus four times the task counter never exceeds 31
plus these charges. Thus a cumulative charge plus loss of at most
79 suffices. The service and field histories must agree on task,
loss and remainder. The model does not guarantee the 79 budget.

### Removing the parser delay bound after a room clear

The alternative in `FieldTo.fresh` allows an arbitrary delay,
even if column 29 is never drawn. `RoomClear.bufferExit` proves
that running the clear routine at `$90cc` with any incoming Y
clears all 416 buffer bytes. The private renderer check verifies
the loop bytes as well as the layout. In py65 all 256 initial
Y values passed with RAM filled with `$a5`, including checks of
the stack exclusion and the partial page-seven sweep.

`Fresh` allows the initial 24 columns to be filled in any order.
The seven cells start empty. The draw itself can only add a
coin there. The abstract restore rule even allows that coin
before the draw, since the saved history need not precede the
restore. With these rules, the limit of 607 camera pixels now
suffices. This still assumes normal room initialisation, the
buffer projection of later writes and a forward parser path.

`Outstanding.noTimedArc` derives that upper limit for a competitive
rising arc. The opening window puts Mario at pixel 96 or earlier
by update 50. The overall deficit through recovery is at most
21,616 subpixels, of which at least 7,136 come after release.
An impact below pixel 469 and at most 17 pixels of drift then
put release at update 217 or earlier. Assume the camera starts
update 51 no farther right than Mario and charge three pixels
per update with ten more available across the entire prefix.
The camera reaches at most 96 + 167 × 3 + 10 = 607 by release.
The proof needs no lower bound on scroll or parser service.
As before, classification of all possible contacts remains open.

### Testing the parser and camera projections

QuickNES starts each branch from Maru's frame 6582. The comparison
covers the initial state and 240 updates, including cursor and
13-row comparisons against py65 at draws 24 through 29 when reached.
The table counts branches. A visit means a frame at X 462–473
and Y 72–176 on vertical page one. This does not imply a collision.

| Controls after room entry | Branches | Drew 29 | Visited |
| --- | ---: | ---: | ---: |
| Movie control | 1 | 1 | 1 |
| Randomised run | 16 | 5 | 0 |
| Late changes to the movie | 16 | 16 | 16 |
| Single jump | 32 | 0 | 0 |
| Earlier jump and second jump at update 145 | 32 | 30 | 0 |
| Three jumps with earlier second jump | 32 | 32 | 24 |

The last two groups were exploratory follow-ups. X alone counted
16 spurious visits in the two-jump group while Mario fell below
the room. All 31,089 observations agreed with the checked clock
and tile conditions, including 19,440 pre-draw snapshots. Across
all branches the camera never exceeded three pixels per update
from 51 through 217 and reached at most pixel 359 at 217.
Maximum remainder was 33. The highest
cumulative charge was seven pixels. Both coin states
occurred in the visit window. Two processes produced CSV SHA-256
`a4024119c143640a37f1624851c818cfeb4e0fa75d24374a7a0cc6ae9dce53f3`
with the QuickNES core above and movie SHA-256
`270f0c3ddcbedd110fb1eb76b23eccfa80a5e4f07183eb35efdeed250599c2cd`.
These branches share a save state. Frame snapshots cannot exclude
transient writes between samples or establish the credit cap for
arbitrary play.

### Ruling out the seven-push witness

[Recovery](../Speedrun/Recovery.lean) starts with packed velocity at
most 255. Allow a gain of 456 even on the first update, when the
absolute speed byte can still be stale. On subsequent moves from
packed velocity 256–6,399, facing right limits the gain to 228.
A gain above 416 in that range requires the ground running table
and leaves Mario facing right. Thus the extra 40 cannot accumulate.

Lean proves a ceiling of 335 + 416i on packed velocity after i
moves for i ≤ 15, tightened to 295 + 416i when facing away.
Even on move 14 the upper bound is 6,159, below the airborne
running threshold. After move 15 grant 456 per move. Summing the
high bytes gives at most **3,312 subpixels** in 15 moves, and a
loss of at least 7,104 in 21. A seven-pixel drift can gain at most
seven plus thirteen whole pixels, minus one at impact. That leaves
the lead at most 131. `FourTwo.seven_unphysical` proves that the
synthetic seven-push path cannot satisfy these local constraints.

The [cartridge check](../tools/prove_accel.py) specialises
[the left-wall push](../Speedrun/Impede.lean) and
[the motion calls](../Speedrun/RecoveryCPU.lean) to the NTSC ROM.
The push adds one pixel, sets the timer to 16 and leaves the
force byte while clearing the speed byte. The motion proof tracks
facing, velocity and position even when collision filtering changes
the input to friction. It assumes the normal land tables, selector
and animation inputs at the specified call boundaries, no spring,
and rightward movement direction for a positive speed byte. The recovery
argument requires that successive moves have no extra forward
corrections. A new push can invalidate that premise.

### Where an earlier frame rule could still hide

[FreezeSearch](../Speedrun/FreezeSearch.lean) allows arbitrary
contact durations without the slow recovery assumption. Each
episode still has a 1.5-pixel impact cap, at most a pixel per
subsequent tick on average, a 15-move freeze allowance and 21
disjoint recovery moves. Each costs at least 7,744 subpixels.
The opening, braking and pipe position leave only 14,224 for
all episodes on a 576-tick main-room path.

`FourTwo.threat` proves that beating 1,891 frames in this search
model requires **exactly one episode**. Write k for updates after
impact through the final push and d for their gain in subpixels.
Then 8 ≤ k ≤ 17, d > 1,808 and 640k ≤ d + 6,864. The camera needs
21 whole pixels from just after impact through recovery move 15.
If the first recovery move also ends at packed velocity ≤ 255,
the remaining 14 moves give at most 2,912 subpixels. The release
must then be at least 2,464 subpixels beyond the integer pixel
occupied just after impact.

The global proof accepts these paths if every candidate release
has the skid protection below. The earlier slowdown or camera
certificates also suffice independently. The stronger 14,560
charge in `Offsets.narrow` uses a wider range through k = 18.

### Why a fast release needs airborne movement

[Skid.Run.price](../Speedrun/Skid.lean) proves that nine moves
obeying the ground skid restrictions suffice to miss the earlier
frame rule, even granting fast airborne acceleration afterwards.
The full argument needs 27 recovery moves before braking. At
X ≤ 1,265, the remaining 83 pixels take at least 34 ticks, so
all 27 fit before the last six.

Start with speed byte zero and movement direction left after a
push to the right. On a ground update, pressing a different
direction at low speed clears the old velocity before friction.
Keeping Left cannot accelerate to the right. The first move can
therefore reach at most 456 packed units. On moves two through
nine, while the incoming speed byte is 1–10, ending with a
non-right facing either restarts at most at 456 or preserves
a non-right facing without increasing speed. Lean derives both
conditions even when the collision mask changes the buttons
seen by friction.

The packed speed ceiling is 912 on move two, then 1,167 on
move three. A speed above 711 forces right facing through
move nine. Thus the fastest paths add at most 228 per move to
the ceiling through move ten. From there grant the airborne
turn allowance through move 19, then 456 per move.

| Quantity | Subpixels |
| --- | ---: |
| Maximum travel in the first 15 recovery moves | 2,224 |
| Minimum loss on impact | 256 |
| Minimum loss in the required twelve or more drift ticks | 4,608 |
| Minimum loss across 27 recovery moves | 9,376 |
| Total minimum loss | **14,240** |
| Budget for the earlier frame rule | **14,224** |

[Skid.airborne](../Speedrun/SkidCPU.lean) makes the escape
condition precise. In a matching sequence of ROM movement calls,
a candidate release at X ≤ 1,265 needs a positive speed byte
after an air update within the first nine moves. The sequence
allows arbitrary controller choices with the selector, animation
and friction inputs related as specified in `Call`. The model
links position, velocity and facing across calls. It allows an
intervening collision to reset speed while cancelling forward
movement. It assumes the first movement direction and the
required call boundaries. It does not prove every real recovery
can be decomposed this way.

[Skid.noReset](../Speedrun/SkidReset.lean) rules out any packed
speed ≤ 255 on recovery moves four through fourteen. This holds for
every candidate, independently of the wall geometry. Split the
movement bound at the slow move and start a fresh recovery from
there. For moves four to twelve, the loss by move fifteen is
at least 7,552 subpixels,
forcing thirteen drift ticks to attain the required lead. By
move 21 the recovery alone costs at least 9,040. Adding 256 for
impact and 13 × 384 for drift gives 14,288, exceeding the budget
by 64 subpixels. For a reset on moves thirteen or fourteen the
bounds are 7,040 and 10,096. Even eleven drift ticks put the cost
at 14,576. The stronger opening also excludes a reset on move three.

### Shorter recovery proof with the exact opening

With the extra 784 subpixels charged by the opening, a 576-tick
room leaves only **13,440** for the middle. The [global route
model](../Speedrun/FourTwo.lean) uses this stronger bound when
an opening trace is available. It still accepts the coarser
window and the old recovery proof on their own.

[Skid.shortlist](../Speedrun/SkidReset.lean) now requires
8 ≤ k ≤ 15 and 640k ≤ d + 6,080. A reset on move three costs
at least 8,640 over recovery and forces at least twelve drift
ticks. Including impact gives 13,504, already 64 over budget.

[RecoveryPairs](../Speedrun/RecoveryPairs.lean) sharpens both
recovery bounds. On moves six and fourteen, facing away costs a
speed byte now and facing right costs one on the next move. That
saves 32 subpixels overall. One abstract trace attains both the
15-move maximum of **3,280** and the 21-move minimum loss of
**7,136**. Its reachability in the game is unknown.

[Skid.schedule](../Speedrun/SkidDrift.lean) uses these bounds with
the separate opening and finish deadlines. Write a for the tick
before impact, b for the release tick, k = b − a − 1 and d for
the gain from impact to release. The impact costs at least 256,
leaving 6,048 for drift. For k ≥ 13 this gives 256k − d ≤ 1,056.
For k ≤ 12 the camera needs d ≥ 1,841 even with a favourable pixel
fraction. So the shortfall from one pixel per tick is at most
**1,231 subpixels**. If the impact pixel is 466–468 and the shortfall
is at least four pixels, only these possibilities remain. Position
ranges are inclusive in subpixels. The longer recovery and braking
proof below eliminates all three under additional motion evidence.

| a | b | X after impact | X at release |
|---:|---:|---:|---:|
| 199 | 212 | 119344–119551 | 121392–121599 |
| 199 | 213 | 119536–119568 | 121840–121872 |
| 200 | 213 | 119792–120063 | 121840–122111 |

For any impact position with that four-pixel shortfall, the
eight-call proof with nonnegative starting velocity requires **an
airborne first move** ending with packed speed at least 512 and
facing away from Right. Otherwise the turn restriction on move
two gives at most 3,072 travel in fifteen moves and at least 7,440
loss in 21. The camera then requires at least thirteen drift ticks,
costing at least 256 + 13 × 384 + 1,024 + 7,440 = 13,712 in total.
`Skid.necessaryAir` passes this restriction to the specific contact
branch of `Skid.openingRooms`. Given the opening, budget and camera
requirements, `Skid.fastRelease` needs only the recovery trace to
prove the 512 threshold. If the first speed is smaller, the turn
restriction in the slow recovery proof is unnecessary.

Eight movement calls suffice for the following test. If the first
nine speeds stay within `prefixLimit`, the ninth is at most 2,535. Grant airborne turns thereafter and full acceleration
after move 19. Allow packed speeds of 711 and 939 on moves one
and two. The first 15 moves add at most 2,304 subpixels, requiring
twelve drift ticks. The first 21 recovery moves cost at least 8,720.
Together with impact and drift this costs 13,584, exceeding the
budget by 144. No further recovery space before braking is needed.

`Skid.openingRooms` uses these bounds directly in `FourTwo.Rooms`.
It needs movement call evidence for eight updates and a 21-move
recovery trace. There are now two ways to establish coverage.

* [Skid.rightPrefix](../Speedrun/SkidJump.lean) needs no wall
  location or ceiling data. Suppose Mario faces right at some
  move j from two through eight, with packed velocity at least
  256 and speeds through j bounded by `Skid.prefixLimit`. For example,
  at move two the upper bounds are 711 and 939. At these speeds
  an airborne call preserves facing. Turning away on the ground
  resets velocity before friction. Since facing and movement
  agreed on entry, the undoubled gain is at most 228. A later
  intervention can leave up to 255, still below the 256 needed
  on moves three through nine. So Mario must keep facing right
  through move eight. Each gain is at most 228, keeping him
  below the skid threshold and giving the same ninth speed bound.
* With nonnegative initial packed velocity,
  [Skid.fastAir](../Speedrun/SkidJump.lean) requires an air call
  on move one ending above 483 facing away from Right, or an air
  call on moves two to four going from 256–711 to above 711 while
  facing away from Right at both ends. Only these calls require
  the impact range 466–468 and collision geometry below, and a
  selector check can discharge the first call independently.
  Alternatively, supply that geometry on airborne moves one
  and two and the first airborne move among three and four.

To see the four-move deadline, exclude those air calls. If Mario
ends the first move facing right he can have speed 711, but the
next gain at positive speed is at most 228. Facing away permits
a gain of 456 from at most 483. Both give 939 on move two. On
later moves, ground calls below 2,816 ending away from Right can
only restart or coast. Without an airborne escape, facing away
bounds the speed by 711, so move three reaches at most 1,167.
Facing right on move four already fails by `rightPrefix`.

[Skid.fourPrice](../Speedrun/SkidReset.lean) handles the other
case. Moves three and four must have positive speed bytes. Turning
away from Right between them would clear the byte. Thus if move
four ends facing away, so does move three. Allow speeds of 711,
939 and 711 on the first three moves. Restart the relaxed trace
at a fictitious speed of 255 so its first move covers any fourth
speed up to 711. The resulting deficits through moves 15 and 21
are 7,312 and 8,624. Eleven drift ticks and the most favourable
pixel fraction give at most 2,816 + 2,288 + 255 = 5,359 subpixels
towards the required 5,376. Twelve ticks give a total cost of
256 + 4,608 + 8,624 = 13,488, over budget by 48.

### Right-wall contacts on the first two recovery moves

[SecondReset.lean](../Speedrun/SecondReset.lean) applies anywhere in
the underground room with 26 moves left before braking. It uses the
opening, the single-contact candidate for the earlier frame rule, a
room of at most 576 ticks and a 27-call recovery sequence. In
`openingRooms` the time condition follows if release is by tick 523
or the position after the next two moves is at most 1,273 pixels.
Positions and losses below use 256 subpixels per pixel.

If the first recovery move ends at packed speed at most 255,
the remaining fourteen moves can advance at most 2,896 subpixels.
The camera gives a lower bound on drift length and the subsequent
recovery cost gives an upper bound. The middle column includes any
backward correction on move one. The last column charges at least
224 subpixels for hitting the right wall on that move, since Mario
could advance at most 32 before the one-pixel correction.

| Drift ticks | Maximum drift loss plus first-move setback | Maximum drift loss with first wall correction |
| ---: | ---: | ---: |
| 9 | 79 | impossible |
| 10 | 335 | 111 |
| 11 | 591 | 367 |
| 12 | 416 | 192 |
| 13 | 32 | impossible |

After that correction the second move must end at speed byte one or
higher. The first-wall column assumes non-negative speed on entry to
$DF4B. A negative speed skips the correction.

**A right-wall call on move two is impossible.** Suppose the second
move ends at packed speed at most 255. Even allowing 32 subpixels on
move one and 2,528 on the thirteen moves left before the camera test,
ten drift ticks miss by a single subpixel at best. Twelve drift ticks
cost too much to reach the pipe. With eleven, drift loss is at most
192 and the first two moves together can lose at most 160. Move three
must reach at least 512 facing away from Right. Moves four through
seven must be airborne.

This already excludes negative speed at the second wall, which
would leave too little speed for move three. At non-negative speed,
the motion calls give at most 711 packed units on move one and
1,167 before the second wall. Even speed byte four gives only
32 + 64 − 256 = −160 subpixels across both moves. Breaking even on
that bound requires a retained force of at least 248 for the next
acceleration. Byte four with that force needs at least 1,272 packed
units. The contradiction uses the ordinary braking budget.

The wall hypotheses link a pre-correction movement call to a $DF4B
observation by position and velocity. They do not prove which tiles
the game will touch. A separate ROM check exercises two $BF09 calls
and $DF4B with supplied speed bytes. It covers all 256 fractions at
five positions and four force bytes. Speed bytes zero through four
give 25,600 cases at or below −160. Byte five gives 5,120 controls
at −144. These fixtures test the arithmetic only.

```sh
nice ionice -c 3 uv run --no-project tools/prove_accel.py --walls 'Super Mario Bros. (World).zip'
nice ionice -c 3 uv run tools/check_second_reset.py 'Super Mario Bros. (World).zip' > /tmp/second-reset.txt
```

### Carrying the collision mask to the next move

[noLinkedWall](../Speedrun/WallMask.lean) eliminates the entire
first-wall column under a link between the collision and the next
movement. The same opening, room, candidate and recovery hypotheses
apply. A right-wall correction clears Right in $0490 and zeroes the
speed byte $57. With those two facts at the next movement, the
NTSC ground and air routines give packed speed at most 255 for
every controller choice and every force byte. The column requires
at least 256. No assumption about the height of a jump is needed.

The incoming speed can be supplied as non-negative or derived by
`FromPush.forward`. The latter links the preceding drift push to the
first raw movement. The push clears Left and zeroes the speed byte,
so that movement cannot produce negative speed. Its result must
still match the speed observed at the first wall.

[MaskSpan.lean](../Speedrun/MaskSpan.lean) checks all three-byte
windows of the PRG for documented absolute and absolute indexed
writes, including RAM mirrors. The private `--walls` proof uses
the same NTSC PRG for this scan and the movement routines. The
interval must exclude room initialisation at $9145, the background
reset at $DC8E and four other possible instruction addresses at
$F61D, $FA74, $FC3D and $FDF1. For bases below $2000, bounds on the
index depend on the base modulo $800.

| Base modulo $800 | Largest permitted index |
| --- | ---: |
| $391–$400 | 143 |
| $401–$46A | 79 |
| $46B–$490 | 18 |

Indirect stores must miss the mask. Further $DF87 writes may
clear more bits. The proof still needs a valid span between the
observations and continuity of $57. It does not derive a complete
instruction trace from power-on or establish that every candidate
hits this wall. The movement calls assume the ordinary land tables.

**Emulator checks.** Apply the standalone patch to QuickNES at
`26bb785c9deddb66a17717b21bb4e328f03ade32` in a clean checkout
named by `$src`. Run from the proof repository with the NTSC ROM
and Maru movie.

```sh
nice ionice -c 3 git -C "$src" apply --unidiff-zero "$PWD/tools/quicknes-mask.patch"
nice ionice -c 3 make -C "$src" -j 4
nice ionice -c 3 uv run --no-project tools/check_mask_span.py \
  "$src/quicknes_libretro.so" "$rom" "$maru" > /tmp/spans.txt
nice ionice -c 3 uv run tools/check_wall_mask.py "$rom" > /tmp/mask.txt
nice ionice -c 3 uv run tools/check_relaunch.py "$core" "$rom" "$maru" > /tmp/relaunch.txt
nice ionice -c 3 uv run tools/check_bump_fall.py "$core" "$rom" "$maru" > /tmp/bump.txt
```

From frame 6780, replay the original and hold each combination of
A, B, Left and Right after zero to three further original inputs.
Record every return at $DF8A over 40 frames. Four intervals needed
frame 41 to reach $B35D or $B3AC. All 141 preserved the speed byte
and blocked direction throughout. Of 137 Right blocks, 133 had
speed byte zero and four had negative speed. All four Left blocks
had speed byte zero. The log gives trial, return tick, blocked bit,
pixel, mask, speed byte, movement tick, PC, mask and speed byte.
These observations share prefixes and one starting state.

Separately, 49,152 synthetic pairs pass directly from a right-wall
correction to movement. None produced a positive speed byte with
Right blocked. Restoring only Right gave 21,696 positive results.
The sweep covers 12 land tables, all forces, four direction inputs,
both movement paths and both starting values of the Left bit.

The 12,300 synthetic relaunch probes and 60 vertical sequences
explain why a height argument needs care. On the frame 6783 map,
jumping from Y = 144 or 160 at X = 472 can give repeated forward
corrections under a brick. A fresh $52 with zero timer gave five
pushes before landing, a used $23 or active timer gave three.
These sequences omit horizontal movement and intervening game
services. They establish local behaviour only.


### Falling through the first wall

[SecondContact.lean](../Speedrun/SecondContact.lean) allows the
second wall call to select either side. It links the first two raw
movement calls to the wall entry by packed speed and position. The
second incoming speed is at least −912, so even moving left by four
speed bytes cannot offset a forward correction of one pixel. That
would give forward movement on a slow recovery tick. Together with
the right-wall argument this forces a positive speed byte on exit.

[noWallContact](../Speedrun/SkidJump.lean) combines this with the
foot and head probes. A single qualifying contact on moves 2–14
suffices. Move two needs either the first wall correction or the
two linked moves above. For impacts at pixels 466–468, the camera
and drift bounds already place recovery moves 2–8 in the probe
interval. Later moves need direct position evidence.

[FallingBand.lean](../Speedrun/FallingBand.lean) considers a single
fall through one row. Each advancing drift tick must be in offsets
5–15 with non-negative vertical speed. Between advances Y must
increase by at least the incoming speed, and the next speed must be
at least the incoming speed plus the chosen lower bound on gravity,
capped at 1,024. Here gravity is a hypothesis. The horizontal cap
of one pixel per update comes from the ROM-backed drift calls.

| Minimum acceleration in subpixels per tick squared | Maximum drift gain |
| ---: | ---: |
| 96 | 9 pixels |
| 112 | 8 pixels |
| 144 | 7 pixels |

More than eight pixels requires an initial downward speed of at most
15 subpixels per tick at an advancing probe. Even nine pixels fail
all three rows of the first-wall correction table. Seven pixels fail
the camera test independently of the subsequent recovery.

[FallLaunch.lean](../Speedrun/FallLaunch.lean) allows multiple rows
in one uninterrupted fast jump, any integer launch height, hold
lengths 1–32 and any delay before drift. Assume each advancing tick
is a descending foot push. Every eight consecutive descending
probes include an offset 0–4. This costs at least 256 subpixels of
drift, leaving only the eleven-tick row with a budget of 367. Only
one interruption is affordable. By tick eight the speed is at least
1,008, so the last four probes also include an offset 0–4. Thus the
interruption must be **tick eight**. Every other tick has to gain
at least 145 subpixels.

Timing alone allows this. For example, the kernel checked this
vertical sequence from Y = 176 with hold 11 and delay 17.

```text
118 118 119 120 122 124 127 130 134 138 142
```

The free flight predicts speed 1,032 at Y = 130.
[BandLanding.lean](../Speedrun/BandLanding.lean) checks $DCF6
through the vertical speed stores and the start of the side probes.
For impacts at pixels 466–468 the interruption places the foot
probe within pixels 468–476 even allowing a one-pixel correction
either way. For the three landing windows at Y = 128–132, 144–148
and 160–164 the ROM zeroes both speed bytes. The predicted speed
must be positive. This rules out the uninterrupted fast flight
with a first-move wall correction under the stated conditions.

The vertical exclusion requires the advancing probes to be within
Y = 117–175 and the interruption to use the small-player layout,
a non-negative vertical speed byte, no spring, an empty left tile
and a solid $52 right tile. In the last row this requires the coin
to be gone. A relaunch, a change of tiles or a gain from a different
probe still needs its own argument.

### Two landing opportunities without a recovery wall

[DriftLanding.lean](../Speedrun/DriftLanding.lean) excludes an
uninterrupted fast jump at impact pixels **465–475**. The argument
allows pauses, retreats, ordinary movement and wall corrections.
It needs no wall contact on recovery, no opening estimate and no
extra room before braking. It applies to the single episode that
would have to beat the earlier frame rule.

The recovery bound of 3,280 subpixels and the camera requirement
of 21 whole pixels force release at least 2,096 subpixels beyond
the integer impact pixel. From pixel 465 this is already pixel 473
plus 48 subpixels. But `releaseBelow473` puts release strictly
before 473 under the following conditions.

* Each drift update advances by at most 256 subpixels. The room
  certificate obtains this from `DriftCall`.
* The relevant gains fit one ordinary fast jump with a common
  integer height offset, hold of 1–32 and arbitrary initial delay.
  At each such probe Mario is descending at Y = 117–175 with
  within-row offset 5–15. Gains ending below both pixel 469 and
  the final seven pixels of drift need no vertical evidence.
* A non-advancing crossing between gains, at within-row offset
  0–4 and exit pixel 469–482, has the specified landing observation
  when the earlier gain reached the threshold above. The probe may
  differ by one pixel either way. This uses the small-player feet,
  no spring, non-negative vertical speed byte, column 29 clear
  and column 30 containing $52 or $23. The last row can require
  collecting the coin first. The predicted vertical speed must
  survive through the foot routine for the flight to continue.

Take the last visit below the smaller of pixel 476 and seven pixels
short of release. The next move advances. At most seven updates
later, the jump reaches a landing window. At least one further
advance must follow because the starting position was strictly
below the threshold. The one-pixel cap places the crossing exit
below 483. A landing at or beyond 469 would zero the vertical
speed while the continuing jump requires positive speed. Hence
the crossing exits below 469.

To enter a later foot band the jump must now reach vertical speed
512 or higher. At a lower speed at most three updates have elapsed
since the first advance, each travelling at most 367 subpixels.
Their total is too small to cross a row boundary and reach offset
five. Starting at 512, four intervals already travel at least
512 + 656 + 800 + 944 = 2,912 subpixels, exceeding the 2,816-wide
band. The fast jump cannot skip the landing window. If release
reached pixel 473, start again at the last visit below 469 after
the first crossing. This forces a second crossing, this time with
exit at least 469, contradicting continued flight.

The four-probe limit is tight for the vertical model alone.
`fourAfterCrossing` checks a launch at Y = 163 with hold 3. From
update 12 the heights are 127, 128, 129, 131, **133, 136, 139, 143**,
147. The second band starts at speed 712. An exploratory sweep of
32 holds, 16 offsets and starting updates 0–79 found 27 cases with
four probes in the second band. These overlap and do not establish
a reachable jump from that height. Reproduce the individual rows
with `uv run --no-project tools/check_flight_windows.py`.

`columnRooms` accepts this exclusion alongside the existing
protection certificate for other contenders. It does not show
that all gains fit one jump. A landing followed by a relaunch,
a head collision changing gravity, or advances outside these
bands need separate coverage. The proof also leaves the map,
controller-to-call linkage and completeness of contact episodes
as assumptions.

The independent `footBoundary` check tests a different question.
At X = 461–467, both foot reads see zero throughout the four
advancing bands when column 29 is clear. A nonempty foot read
followed by a one-pixel forward correction in the tested region
therefore finishes at or beyond 469. This does not constrain
ordinary motion or a side probe. The two-crossing proof does
not require every gain to be a foot correction.

Run the local Lean proof and independent cartridge test with

```sh
nice ionice -c 3 uv run --no-project tools/prove_accel.py --walls "$rom"
nice ionice -c 3 uv run tools/check_drift_landing.py "$core" "$rom" "$maru" > /tmp/landings.txt
```

The py65 sweep starts at $DCF6 on the frame 6783 map with prescribed
RAM. All 960 landing cases cleared both vertical speed bytes. They
cover 16 pixels, 15 heights, two tiles and both Down states. All
308 clear cases retained speed and read two zeros. Moving right
to pixel 468 or placing a solid tile in column 29 reached $DF4B
in all 44 cases per control. These are isolated calls.


### Two consecutive fast airborne moves

[AirPair.lean](../Speedrun/AirPair.lean) and
[PairDeadline.lean](../Speedrun/PairDeadline.lean) force a pair
among the first ten recovery moves. Both movements use the air
routine and finish facing away from Right. Numbering from one,
their packed speeds exceed 295 + 228i and 483 + 228(i+1) for
moves i and i+1. Assume nonnegative release speed, ten movement
calls and the opening and recovery bounds.

Without such a pair, the first fifteen moves gain at most 2,368
subpixels. Even with a starting fraction of 255 the camera requires
5,376 − 255 − 2,368 = 2,753 subpixels of drift. Eleven ticks are
necessary. The following costs include the opening, impact and
eleven full drift moves, through the stated recovery horizon.

| Recovery moves | Recovery loss | Total minimum loss |
| ---: | ---: | ---: |
| 21 | 8,720 | 21,376 |
| 23 | 8,976 | 21,632 |
| 24 | 9,072 | 21,728 |

The budget is 21,616, so 23 moves suffice without any further
observations. With only 21, a twelfth drift move already costs
too much. Eleven moves require an impact fraction of at least
192 plus the drift shortfall. The opening and impact cost at
least 8,432. At equality the impact position is 640 times the
elapsed ticks minus 8,432, giving fraction 16 or 144. Up to
16 extra units of loss cannot reach 192. Thus the total is at
least **21,393**. A stationary pipe pixel allows only 21,376.
Alternatively, the drift shortfall is at most 63, so the ten
rapid advances proof suffices when its contact evidence is available.

For an impact in pixels 466–468, travel through move nine of
the first qualifying pair's prefix is at most 976 subpixels.
If the pair ends on move ten, the prefix gains at most 1,152
and the next eleven recovery steps cost at least 2,256. Combining
those bounds with the release clock keeps X in pixels 474–487
through the pair. There is no need for a minimum drift shortfall
or the five later selector calls. Only the first pair needs
contact evidence in `PairTrace`.

[AirLanding.lean](../Speedrun/AirLanding.lean) excludes two ordinary
landings in such a pair. The NTSC code at $DD37 accepts offsets
0–4, $DD47 rounds Y down to a multiple of 16 and $DD50 sets the
ground state. A linked dry airborne move then needs a fresh jump,
rising four or five pixels. The resulting offset is 12 or 11.
This assumes the trace links across the intervening routines,
including no spring displacement. A covered foot correction on
either move also forces the speed byte to zero. `pairRooms` needs
this classification only for the qualifying pairs inside the wall.
It permits earlier landings and relaunches.

### Descending into the first wall

[WallDescent.lean](../Speedrun/WallDescent.lean) supplies one
alternative in the global theorem. Assume an impact in pixels
466–468 and a descending release in the foot offsets 5–15 at
Y 117–175. The lower and upper rows use different evidence.

* At Y 133–175, [LowerPassage](../Speedrun/LowerPassage.lean)
  allows an initial fall without a previous landing. Trace ten
  vertical updates, allowing ground waits and fresh launches.
  A downward move adds at most five pixels. It cannot skip a
  landing band. A jump from 144, 160 or 176 hits the brick above.
  On the first qualifying pair, the first move must either meet
  the foot correction or land. The second cannot land immediately
  after a landing. The foot correction clears positive speed.
* At Y 117–127, only the next two moves are needed if release
  is before X 477. A first landing snaps to 128. Waiting there
  or jumping to 123 or 124 leaves the second side probe in range.
  Otherwise the second fall still meets the foot or landing check.
  Both conflict with the required positive second speed byte.

[TopSpan](../Speedrun/TopSpan.lean) can establish the release
limit from the last crossing of X 469. Assume at most a pixel
of progress per remaining update on average. Reaching 477 needs
nine updates. In a single free jump starting at Y ≤ 185, if the
crossing probe is descending at Y ≥ 117 and the final probe is
below 128 numerically, the intervening heights would give nine
consecutive probes in one advancing band. The jump proof excludes
that. A later landing in the lower region stays there under the
lower update model. A new free jump from 128 has at most thirteen
updates, too few to descend back into the band. The proof assumes
these histories cover the interval when the span argument is used.

### Local updates from the last crossing

[LocalDrift.region](../Speedrun/DriftEntry.lean) supplies an
alternative to giving a complete height history at release. Take
the last update from X below 469 to X at least 469. Its exit
pixel must be 469 under the one-pixel cap. Earlier positions can
move backwards and forwards. The proof needs the crossing and
local update observations only from this point on. A separate
[lower entry argument](#counting-from-the-first-wall-reset)
allows a crossing past 469 and individual moves over one pixel.

* A forward side correction cannot cross here on the clear map.
  The ordinary descending foot contact at 469 would clear positive
  speed. For a forward foot correction, the empty probes at 468
  and the foot path establish a descending entry in the foot band.
  An observed landing or a projected upper or lower state can also
  supply the entry.
* Above the wall, a frame at Y 112 may wait or jump. From Y ≤ 111
  a vertical move adds at most five pixels. Assume an ordinary snap
  for an arrival at Y 113–116. The proof then keeps Y ≤ 112.
  [WallAscent](../Speedrun/WallAscent.lean) also permits crossing
  at Y 113–119 on the way up. For launch Y < 129, initial speed
  −1,280 to −1,024 and accelerations 0–144, an ascent still at
  Y ≥ 113 has speed at most −160. The checked adder cannot turn
  that speed positive in one update. This argument assumes the
  stated integration and preservation through the collision.
* [DriftWalk](../Speedrun/DriftWalk.lean) follows a descent from
  Y 117–127 until landing. Consecutive falling updates cannot
  span eight intervals in this band. The proof needs a lower
  bound on gravity, packed height links and, only for low speed
  and gravity, the medium jump phase. Mario stays left of 477.
  If he lands, the proof follows waits until takeoff, then uses
  the top jump and side probe evidence.
* In the lower rows the proof propagates the lower state through
  gravity, snaps, waits and jumps hitting the brick overhead.
  [EarlyTakeoff](../Speedrun/EarlyTakeoff.lean) handles an
  alternative when a jump starts at X ≤ 473 with a cleared
  speed byte. The first eight ordinary airborne moves can gain
  at most 1,024 subpixels in total. A forward correction before
  then would need a side probe on the clear strip or a foot
  transfer while rising. The proof needs motion calls and, for
  such a correction, the side trace or the ordinary jump speed
  bound through the foot probe. A head impact changing vertical
  speed can invalidate the latter bound.
* [CornerJump](../Speedrun/CornerJump.lean) covers interruptions
  during the first four moves from Y 144, 160 or 176. It needs
  the linked horizontal calls, an initial speed of at most 255
  internal units, the five-pixel vertical bound per move and
  the indicated head, side and landing paths. Each ordinary
  rising move retreats by at least 16 subpixels. One pickup at
  Y ≥ 160 can replace a retreat with a gain of at most 32.
  Four rising moves therefore lose at least 1,040 subpixels
  relative to four pixels of progress. If a head hit stops the
  rise sooner, the proof continues from a lower state or uses
  the top landing argument. This can repeat within the drift.
* [CornerFlight](../Speedrun/CornerFlight.lean) allows launch X
  below 475 and horizontal velocity up to 3,183 internal units.
  [CornerHeight](../Speedrun/CornerHeight.lean) obtains the height
  range from the dry jump gate and linked gravity calls with any
  force byte on each move. Starting from Y 144 or 160 there is
  no pickup on the rising path. Four wall retreats cost at least
  1,088 subpixels. From Y 176 we allow one pickup and follow up
  to five moves. Two accelerations of 456 each bring 3,183 to
  4,095, still below one pixel per move. The pickup can gain
  224 subpixels instead of retreating 16. Even allowing that
  gain, five rising moves cost at least 1,120 subpixels. Earlier
  interruptions can resume the lower walk or land on top.

The awkward case is a forward foot push after a head hit at
Y 126. Only the launch from 144 can reach below Y 128 in four
moves. Its first rising move must have raw X < 472, and it
cannot collect the lower coin. Moves two and three retreat at
least 32 subpixels between them. Move four can gain at most
32 before the probes. Thus it still has raw X < 472 and the
head probe is empty. For subsequent top crossing attempts,
the side check accepts either $52 or $23 at $064E. The tile
classifier returns X register 1 or 0 respectively.

Run `uv run tools/check_corner_jump.py CORE ROM MARU_FM2` to
reproduce the linked collision test. It starts at X 471 with
16 subpixel phases, two coin states, and independently varies
direction and speed byte (−1, 0, 1, 2) on each move. It carries
the map and corrected position between calls with prescribed
heights 139, 134, 129, 126. Of 96,864 prefix calls, 12 hit the
brick on move one and eight on move two. Another 5,664 crossed
back below 469 on move three. All 79,104 fourth calls had raw
X < 472, with 42,400 crossing back below 469 afterwards.
The isolated control at X 472, Y 126 advanced to 473 via the
feet. These are synthetic calls on a QuickNES map. They do
not establish controller reachability or coverage of every
collision path.

For the five-move branch run
`uv run tools/check_corner_flight.py CORE ROM MARU_FM2`.
The grid uses both coin states, X from 469 to just below 475 in
sixteenths of a pixel, both directions, launch speeds −5 and −4,
gravity bytes 0, 144 and 255, and initial horizontal speed bytes
−1, 0, 12 and 14. After wall contact the script prescribes
either −1 or 2. After a pickup it increases the nonnegative
part of the speed byte by two, capped at 15. These synthetic
speed choices stress the collision routine independently of
controller reachability.

The first sweep used only 2 after wall contact. All 240 fifth
calls either crossed back below 469 or ended the rise. At maximum
gravity a launch at −4 can reach speed zero on move five, so the
test checks the packed gravity result before classifying that
contact. Including −1 after contact gave 38,232 paired gravity and
background calls from 18,432 initial cases. Of 3,036 fifth calls,
506 ended the rise, 260 crossed back while rising and 2,270
remained in the region while rising. The smallest loss in the
last group was 1,120 subpixels, attaining the bound in the
synthetic model.

For a release at X ≥ 477 the schedule permits **less than four
pixels of loss** relative to a pixel per update from the last
crossing, including the crossing update. If the crossing starts
at impact, use the schedule's high-loss cases. Otherwise four
lost pixels would require at least thirteen updates from below
469. The impact time and recovery bound then force a later
release than the position permits. This rules out the early jump
even without a speed cap on the drift before the crossing.

#### Deriving the aggregate drift bound

The [motion version of the room proof](../Speedrun/DriftRoom.lean)
allows any number of contacts of arbitrary duration. At each impact
it needs a displacement of at most 384 subpixels and packed speed
at most 255 afterwards. `SeriesWith.bumpMotion` derives both from
the ordinary movement cap and a right-wall call at the raw position
with nonnegative wall-entry speed, away from coordinate wrap.
It uses only the position link into the wall call. The sign of the
speed at the wall is a separate premise.

For each contact, supply local speed, facing and displacement
bounds for up to the first 16 subsequent moves, stopping earlier
if the drift ends. The [prefix proof](../Speedrun/DriftAverage.lean)
splits at the last reset before the final move. Induction handles
the part up to the reset. A finite table bounds the distance gained
during uninterrupted acceleration plus the final move, which may
itself reset. This gives at most 256k subpixels over any such
prefix of length k, even with individual moves faster than that.

In a main room of at most 576 ticks the opening costs at least
8,176 subpixels relative to 640 per tick after accounting for the
initial position. Impact costs another 256 and recovery at least
7,136. The pipe and final brake allow a total of 21,616. That leaves
6,048 for drift. Sixteen moves cost at least 6,144, and the room's
640-per-tick cap prevents later moves from making up the difference.
So every drift ends within 15 moves and the prefix bound covers it
in full. Longer rooms already miss the earlier bus with the roof
bound. This argument uses no particular release direction.

Run `uv run tools/check_drift_average.py CORE ROM MARU_FM2` to
check the local inequalities and every prefix in QuickNES. The
starting point is Maru's NTSC frame 6,783 at X = 119,504 subpixels,
with packed velocity 104. Trial 0 replays the original 16 frames.
Trials 1–256 independently choose from the 16 A/B/Left/Right masks
each frame with seed 420016. Trials 257–272 hold each mask for all
16 frames. The tool prints every observation and checks four
deliberately invalid transitions. All 4,368 observations passed.
The largest single advance was 208 in the random trials and 384
in the sustained trials. The shared starting state limits this
check to one impact. The samples extend into recovery and test
the arithmetic inequalities, without checking the CPU call links
or identifying the drift endpoint.

#### Deriving the one-pixel drift cap

[PushChain.limit](../Speedrun/DriftChain.lean) proves that each
drift move advances at most 256 subpixels. It needs a competitive
4-2 schedule and the opening bound, but no particular impact pixel.
The schedule uses the bound on **total** drift progress derived
above or supplied directly.
That bound alone would allow a slow move to pay for a faster one.

Start just after impact with packed velocity at most 255. Link
position, velocity and facing through each [movement call](../Speedrun/BurstCall.lean)
and optional wall correction at `$DF4B`. The last correction must
increase the raw horizontal position without wrapping. Inputs may
vary every update. This assumes ordinary non-swimming movement,
the stated frame, input and speed table conditions, and no other
changes to the linked quantities. Proving that all contenders
supply these calls remains open.

The [burst bound](../Speedrun/BurstBudget.lean) charges the cost
of building up speed after a reset and losing it again. For a
drift of k moves the allowed shortfall from 256k is at most
min(1,231, 6,048 − 384k) subpixels. A move gaining more than 256
needs a retained speed of at least 4,352. It cannot occur in the
first nine moves. The final forward correction needs an incoming
speed below 2,816, ruling out a burst on the last two moves.
The accumulated cost rules out lengths above twelve.

That leaves move ten of twelve. The first ten moves together can
gain at most 1,536 subpixels because moves six and seven cannot
both attain their individual maxima with linked facing. Braking
alone cannot reduce the burst speed below 2,816 on move eleven.
A wall reset then permits at most 48 subpixels of progress, and
the final move at most 256. The shortfall is at least
3,072 − 1,536 − 48 − 256 = 1,232, one above the allowance.

Run `uv run --no-project tools/check_burst_budget.py` to enumerate
the relaxed integer speed model for lengths 1–15. The `push` case
attains the 1,232 bound. Removing the braking constraint in
`no_brake` admits a drop from 4,455 to 2,815 and reduces the loss
to 1,120. These paths test the arithmetic only. They need not be
realisable in the game.

#### Counting separated resets

[DriftCount](../Speedrun/DriftCount.lean) counts updates gaining
more than 64 subpixels and ending with packed velocity at most
255. Call the count c and the drift length k. Unless four positive
speed bytes in a row end with a gain over 64, total progress is
at most 64k + 192c. The first one, two and three positive moves
after a reset cover at most 32, 96 and 192 subpixels respectively.
Later positive moves can gain at most 64 each by the exception
test. The proof does not require monotone movement.

For impact below pixel 469, the clock and displacement constraints
then force these pairs of counted updates.

| Release at or beyond | Minimum count | Minimum index difference |
| --- | ---: | ---: |
| 477 | 8 | 7 |
| 478 | 9 | 8 |
| 479 | 10 | 9 |

Only the first row at a = 200, b = 213 with release below 478
needs the extra deadline of 14,112 lost subpixels through release.
[ResetSpan](../Speedrun/ResetSpan.lean) lets the global proof use
vertical evidence just for such separated pairs. A gap of nine
cannot fit an eleven-pixel descending band under gravity of at
least 96. For a gap of eight, gravity of at least 101 or initial
downward velocity of at least 16 suffices to exclude the pair.
A phase check can also exclude it. For seven the corresponding
thresholds are 135 and 115. These vertical constraints still need
to be established for the relevant probes.

#### How early the first reset must happen

[ResetLaunch](../Speedrun/ImpactJump.lean) gives an alternative
to tracking the fall between the two resets. Write i for the
first counted update and j for the update preceding launch.
At least eight moves remain from i through release, including i.
The drift lasts at most fifteen moves. A launch after impact
therefore has age i − j at most eight. All three ordinary jump
classes are still rising at that age under the gravity envelope.

For an earlier jump, use the leading movement and linked airborne
calls of `ImpactRun`. The opening costs at least 8,176 subpixels,
and recovery costs at least 7,136 out of a total allowance of
21,616. That leaves 6,304. Total drift gains at most one pixel
per move on average. Reserving eight moves at a loss of 384 each
leaves 3,232 for the approach from j through impact and the drift
before i. The approach costs at least 3,248 including that early
drift if a slow or medium jump has already reached its apex.
This contradiction needs no bound on the height at launch.

[ResetSpan](../Speedrun/ResetSpan.lean) also locates the exit
of update i. At most eight moves have elapsed since impact, and
at most fourteen remain. The speed is low at the start of each
of those two intervals, so the average bound applies separately.
Starting below 469 and releasing at or beyond 477 puts the exit
in pixels 463–476. Given the ordinary movement, side or foot
observations in `ResetSign`, a gain above 64 rules out the first
two explanations. The sign branch on the foot path then gives
nonnegative vertical speed. This excludes the launches above.
A fast jump already in progress at impact, a changed vertical
speed outside the envelope or an uncovered collision still needs
separate evidence.

#### Seven resets on the final approach

[ResetLimits](../Speedrun/ResetLimits.lean) starts from the last
position below 469. Call its index r. If this is the initial
post-impact position, the eight-reset bound already applies.
Otherwise r ≥ 201 and at most fourteen moves remain. Even starting
partway through an acceleration, a suffix of k moves with c large
resets covers at most 80k + 176c + 16 subpixels.

To see why, exclude the four-move exception as above. A gain
above 64 with a positive exit speed must be the third positive
speed in a row. It gains at most 96, and its predecessor at most
64. Charge the pair 160. The extra 16 covers a suffix starting
at the second member of a pair. Large resets cost 256 each.

Six large resets in twelve moves cover at most 2,032 subpixels.
Reaching 477 from below 469 takes more than 2,048. For thirteen
or fourteen moves, release is on tick 214 or later, so the
14,480 loss deadline requires X ≥ 122,480. Even fourteen moves
with six large resets cover only 2,192, short of the required
2,417. Thus at least seven resets occur from r onwards.

Select three resets i ≤ m < j. The outer two are at least seven
updates apart. From m onwards all exits are at or beyond 469,
and j ≥ m + 6. The exit at m is below 479. The proof allows
earlier reversals and does not assume consecutive resets.

#### Fast jumps and skipped landings

[FastSpan](../Speedrun/FastSpan.lean) uses only the fall from
m to j. The middle and last probes have offsets 5–15. During
this interval the player is between Y = 117 and 175. Any
intermediate landing window is in the checked horizontal range
469–482. Under the landing trace, the cartridge clears vertical
speed there, incompatible with a continuing fall. Hence the
trajectory must either stay in one row or skip a landing window.

Seven intervals with gravity at least 135 travel too far for
one row. For six, an initial speed of 132 suffices, since
6 × 132 + 15 × 135 = 2,817 subpixels. In that case i < m,
and a fast jump already descending at i has speed at least
144 by m. [FastTrace](../Speedrun/FastTrace.lean) uses the sign
branch at i only in this shorter case. The checks at m and j
use the side and foot paths, with a direct offset observation
permitted for the last probe beyond the checked side columns.

A six-pixel step can skip the entire landing window. The
[phase proof](../Speedrun/CoastPhase.lean) shows that the only
speed above 1,280 is 1,288. A skip requires launch pixel 7
modulo 8. The stronger `skipNeighbour` lemma works even then.
The pre-step offset must be 4,088–4,095. Three steps earlier
it was 1,088–1,095, and four steps later it is 256–263. Both
are landing offsets. At least one neighbour falls within any
seven-probe interval containing the step. Thus an isolated skip
cannot save this uninterrupted jump, for any launch fraction.

Run `uv run tools/check_fast_skip.py ROM` to check the NTSC
gravity routine in py65. Each update uses the previous RAM
output, with the gravity byte supplied externally. Tick zero is
the launch update. Fractions range from 0 to 255 inclusive.

| Launch Y | Holds | Calls | Six-pixel moves | Skips |
| ---: | --- | ---: | ---: | ---: |
| 176 | 1–32 | 248,832 | 16 | 0 |
| 175 | 3 and 21 | 14,616 | 16 | 8 |
| 167 | 3 and 21 | 14,616 | 16 | 8 |

The skips at 175 use hold 3, fractions 8–15 and tick 20.
Those at 167 use hold 21, fractions 168–175 and tick 33.
Both neighbouring offsets matched in all 16 cases. These
synthetic calls omit collisions and do not show that the
exceptional launches are reachable. The global proof still
needs coverage of the movement, tile and landing traces,
including interruptions or relaunches inside the wall.

#### Landing between resets

A large reset gains more than 64 subpixels and leaves no positive
horizontal speed byte. Consider the drift after impact in pixels
466–468, ending at or beyond 477. The following arguments require
the contender and opening bounds and exclude `FastFour` as in the
count proof. They apply to the drift before recovery.

* [ResetGap](../Speedrun/ResetGap.lean) shows that six updates
  without a large reset lose at least 1,040 subpixels against a
  pixel per update. The schedule allows less than 1,024. From any
  interruption up to the final selected reset there must therefore
  be a reset within six updates, counting the interruption itself.
  If Mario leaves the checked strip early, the prefix ending just
  before the first exit at 479 or beyond already needs nine resets.
* [Restart](../Speedrun/Restart.lean) checks the foot probe at a
  forced reset. In pixels 463–478 the supplied collision path needs
  nonnegative vertical speed and a height offset of at least five
  pixels. An ordinary landing has offset at most four. A linked
  ground update stays within the first pixel. A new jump following
  the ordinary gravity bound still has negative speed even if Mario
  waited before taking off. A head collision can break that bound.
* [ResetRetreat](../Speedrun/ResetRetreat.lean) handles two backward
  corrections irrespective of vertical motion. Each must leave no
  positive speed byte and satisfy the displacement bound for a
  one-pixel retreat after at most 456 units of acceleration. Charging
  the preceding acceleration from the last low speed gives at least
  480 subpixels lost per correction. The total of 960 contradicts
  the schedule with the extra recovery deadline at impact 200 and
  release 213 in pixel 477.
  [SideRetreat](../Speedrun/SideRetreat.lean) derives the correction
  from a linked airborne movement and right-wall call starting in
  pixels 469–475 with raw X below 478 and probe Y in 72–183. The
  wall routine leaves a negative incoming velocity alone. A
  nonnegative speed on either side of the call suffices to show
  that it subtracted one pixel and retained the fractional speed.

The [QuickNES experiment](landing-resets.md) shows why these cases
are separate. In HappyLee's replay the landings at ticks 7 and 11
each moved Mario back 256 subpixels with zero horizontal speed
before and after. Both following jumps hit a block immediately.
The two retreats satisfy the local inequalities. Applying the proof
to any rival still requires both to lie within its drift and the
other timing and movement hypotheses to hold.

#### A single retreat followed by a head collision

[RetreatCount](../Speedrun/RetreatCount.lean) bounds the loss
against one pixel per update by 927 subpixels using the extra
recovery deadline above. Three consecutive positive speed bytes
before a backwards correction already cost too much, including
the correction itself. With at most two, acceleration buys at
most six sixteenths of a pixel on the correction. Mario therefore
moves back at least 160 subpixels net. The proof also accepts that
displacement directly with a nonpositive exit speed byte.

Split the drift at the retreat. On each side, n updates with r
large resets cover at most 64n + 192r subpixels. Applying the
opening and recovery clocks to the sum, with the retreat charged
separately, raises the required count by one.

| End pixel | Ordinary minimum | With one retreat |
| --- | ---: | ---: |
| 477 | 8 | 9 |
| 478 | 9 | 10 |
| 479 or deeper | 10 | 11 |

[RetreatFall](../Speedrun/RetreatFall.lean) lets the two sides
contain several falling passes. On each pass, two large resets
k updates apart are impossible if the first probe must reach the
row boundary in k updates and the last probe must still be above
it. The caller must supply those height and speed bounds and the
intervening descent. The proof uses acceleration of at least 96
up to a speed of 1,024 and permits faster falls.

[RetreatBump](../Speedrun/RetreatBump.lean) can instead leave the
entire preceding vertical history open. The retreat costs at least
416 against the one-pixel schedule. That leaves at most 511, so the
suffix can have at most two updates in excess of its reset count.
If the first probe is within four pixels of the boundary, the
minimum distances below bound the remaining progress, provided
all later large resets still belong to that falling pass.

| Initial downward speed | Updates | Minimum descent | Maximum X gain |
| ---: | ---: | ---: | ---: |
| 256 | 3 | 1,056 | 3½ pixels |
| 13 | 5 | 1,025 | 5½ pixels |

For example, the first reversal in the replay starts at X = 472.375
and speed 288. It cannot reach 477 on that pass within budget.
The second starts at X = 474.375 and speed 32. Its individual
bound allows reaching 477. Both retreats in a single drift would
exceed the budget. Further landings, changes of row and later
side pushes still require coverage.

#### Retreats at the first wall

Here slip measures the shortfall from a pixel per drift update,
in units of 1/256 pixel. Under the linked `BurstSteps` bounds,
`fastCost` charges at least 528 for four consecutive positive exit
speed bytes ending with a gain above 64. This includes a run still
in progress at release. A retreat of at least 160 with a nonpositive
exit byte costs at least 416 separately. Together these exceed the
927 budget. `BackMove.net` derives the retreat from the movement
conditions. This removes the separate exclusion of such a burst
when the retreat evidence is available.

With the 24 recovery moves and pipe scroll evidence in
`PipeScroll.FullTail`, the bound is

```
lost x b + 640*(576-n) + 256*h ≤ 13856
```

Here h counts whole pixels past 1348 at pipe entry. For impact
pixels 466–468 and release at or beyond 477, slip is at most 767.
A large reset gains over 64 and ends at packed speed at most 255.
Two other missed resets would cost at least 384 on top of 416.

With one other miss, `BackMove.window` uses the camera condition,
the initial speed bound and the room and pipe budgets to force
a = 200, b = 212 and n = 576. Impact ends at pixel 468 with
fraction 160–255. Release is at pixel 477 with fraction 0–95.
Slip is 672–767. The retreat and miss together lose at least
160 in position. Each of the nine remaining moves gains at least
161. If h = 1 the minimum release fraction rises to 48 and each
gain to at least 209.

In this window the first two recovery moves must both end at
packed speed at least 256 to meet the camera deadline.
`MissWindow.clear` excludes a linked upper-side or foot contact
that would reset either speed. `RetreatSplit` still requires
evidence of such a contact in the window, or the separate drift
checks when every other move is a large reset. Reachability of
the window is open.

#### A side retreat during a single descent

[RetreatBand](../Speedrun/RetreatBand.lean) narrows the case above
when the retreat comes from the side routine at X in [469, 476).
Assume the full recovery and pipe evidence, the linked horizontal
steps and a release at or beyond 477 after impact in [466, 469).
For pairs of large resets eight or more moves apart, supply a fall
through the same eleven-pixel foot band with gravity at least 96
and the usual lower bound on terminal speed. The intervening moves
need no collision labels.

The retreat can neither start the drift nor occupy its last two
moves. With no other missed reset the first and last resets would
be at least nine moves apart, too long for the band. With a miss,
`retreatNecessary` forces a **576-update main room** and the following
sequence. Move indices here denote the transition from x(t) to x(t+1).

| Index | Required observation |
| --- | --- |
| 200 | Impact ends at X in [120000, 120064) subpixels |
| 201 | Missed reset ends at X in [120064, 120128) |
| 202 | Side retreat ends below X = 119904 |
| 203–211 | Nine large resets, starting with downward speed 0–15 |
| 212 | Release, with neither of the two linked recovery contacts |

For a medium jump at the start of that nine-reset sequence,
`MediumFlight.ninthFraction` restricts the launch height to six
ranges. Measure Y downwards from the top of the probe row in
subpixels. Both endpoints are included.

| Launch Y | Speed at 203 |
| --- | --- |
| 12760–12775 | 14 |
| 14220–14283 | 8 |
| 15494–15605 | 2 |
| 18414–18429 | 14 |
| 18884–18947 | 8 |
| 19168–19279 | 2 |

A launch at a multiple of 16 pixels plus any fraction in [0, 1)
pixels misses all six ranges. `ninthExample` checks the first lower
endpoint in the vertical model. It supplies no horizontal trace.
`sideBandContact` feeds the exclusion into the global contact proof.
For other launch positions a matching phase can still require a
recovery check if the approach is unknown.

#### Can the approach produce that jump?

[LinkedRetreat](../Speedrun/RetreatFlight.lean) excludes all six
ranges and every other launch height under the linked movement
assumptions. The contradiction comes from the speed needed to
arrive in time. One pixel is 256 subpixels.

1. The [retreat window](../Speedrun/RetreatBand.lean) forces the
   schedule above for the specified side retreat, deep release,
   recovery and pipe tail. Pairs of large resets at least eight
   moves apart must share a descending band with gravity at least
   96 up to the speed cap. In particular the probes at 203 and
   211 can differ by at most 2,815 subpixels vertically.
2. [The opening](../Speedrun/Drop50.lean) and the impact together
   leave only 208 subpixels of slack. Every move from 47 through
   199 must gain at least 432 subpixels. The [cache proof](../Speedrun/DropCache.lean)
   links the movement calls gaining at least that much from move
   34 until launch. They refresh the saved speed at $0700 to at
   least 27 or preserve it while coasting in the air. Before 50
   the bypass must also agree with the opening frame model. Speed
   at 34 is too low to coast all the way to 48. This establishes
   the bound at 48 even with an arbitrary initial saved byte.
   [One wall handler](../Speedrun/ApproachWall.lean) preserves
   the byte and can give a forward push only at non-positive
   speed, for a net gain of at most 256.
3. Link a dry jump to probe 203 through uninterrupted vertical
   speed updates using the selected rates. The allowed initial
   speeds paired with their rates put launch at move 167–196. The saved speed
   therefore selects falling force 144. The [first linked falling
   update](../Speedrun/RetreatSpeed.lean) gives speed at least
   144 at 204. Even allowing gravity 96 thereafter, the seven
   remaining moves cover at least 3,024 subpixels. That exceeds
   the band by 209.

There is also a [short check](../Speedrun/RetreatForce.lean) when
the approach is unavailable. If the first two updates use the
same falling force, it can be at most 105. Even 106 gives at
least 106 subpixels on the second move and 2,712 more on the
last six. Of the dry jump forces 112, 96 and 144, only 96 fits.
`ContactCode.mediumOnly` therefore requires a saved speed of 16–24
if those two calls use the rate from a dry launch. This check
needs neither the launch frame nor a speed history.

`globalLinkedRetreat` applies the approach argument to the same
4-2 witness as the global search. It does not prove that every
earlier play supplies these calls. Changes of row, interrupted
flights and other contact patterns remain open.

#### Can eight rapid moves cross the wall?

[EightContact](../Speedrun/EightContact.lean) allows any impact
time. Consider a drift of exactly eight moves after impact in
pixels 463–470. The camera needs 21 whole pixels. The first
15 recovery moves can supply at most 3,280 subpixels and the
starting fraction at most 255. The drift must therefore supply
at least 1,841 of the possible 2,048 subpixels.

[TightBurst](../Speedrun/TightBurst.lean) handles drifts of up to
15 moves from a cleared speed byte. If the loss against one pixel
per move is at most 223, every move ends at packed speed at most
255. A suffix of positive speed bytes starting just after the
last reset costs at least 224 by the acceleration table. Removing
the final reset cannot increase the loss. Repeating the argument
backwards establishes the one-pixel cap throughout. Each gain is
therefore at least 33 subpixels, or at least 49 for the eight-move
case. Longer drifts with loss at most 223 also qualify.

The proof uses the first eight moves in that case. It also accepts
any eight consecutive moves within a drift with gains of at least
33 and end pixels in 463–478. The observations still required are
as follows.

* Link the dry jump selector to the first probe by vertical speed
  and the selected gravity rates. If a slower launch occurred before
  impact, supply its horizontal approach through impact as
  `ImpactRun`. The first descending probe would then be too early
  under the room budget. A jump after impact is also too young.
  This forces falling gravity 144 for the surviving launch.
* Supply the ordinary, side or foot path for the first probe and,
  for the fast jump, the seven following probes. The large gains
  force foot contacts. [EightPassage](../Speedrun/EightPassage.lean)
  follows the two foot reads through wall return, then airborne
  movement and the path back to the next probe. The vertical state
  must be linked at these boundaries. The entry height, downward
  sign, offset 5–15 and preservation across the wall handler follow
  from the code checks.
* The first four falling calls use the launch rate. The remaining
  three may use any rate from 96 to 144. The [row proof](../Speedrun/VaryingProbes.lean)
  shows that seven or more consecutive qualifying probes stay in
  one row under its speed and clamp bounds. Across eight probes
  the minimum descent is 2,880 subpixels, exceeding the available
  2,815. No launch height, fixed button hold or common row needs
  to be supplied.

The [move 203 alternative](../Speedrun/NineDrift.lean) uses the
saved-speed proof above in place of `ImpactRun`. Assume impact at
200, X at 201 at least 120,000 and X at 203 at most 120,031.
Under the linked probes, reaching pixel 476 at 211 requires
breaking at least one of the first four falling-rate links. Reaching pixel 477
at 212 is impossible even if only the first rate is linked.
Both statements concern intervals still in drift. Neither needs
a prescribed retreat on move 202. [DriftEndpoint](../Speedrun/DriftEndpoint.lean)
derives the one-pixel cap for either proposed crossing from the
horizontal motion prefix. Without a reset at 203, 204 or 205,
moves 203 and 204 lose at least 304 subpixels, while the last
two can recover at most 64.

The py65 check in `tools/check_nine_probes.py` above also tests
the row argument. The six-probe control starts at packed height
30,618 with downward speed 1,000 and gravity 144. The probes visit
rows 7, 7, 7, 8, 8, 8 before the seventh hits a landing offset.
This is a prescribed state. The sweep uses the three dry launch
classes, integer origins 116–187, holds 1–32 and 64 updates per
trajectory. All 442,368 gravity updates matched. The table counts
overlapping windows at heights below 207 pixels, independently
of the older nine-probe filter.

| Launch | Seven probes | Crossing rows | Eight probes |
| --- | ---: | ---: | ---: |
| Slow | 598 | 0 | 102 |
| Medium | 922 | 0 | 271 |
| Fast | 146 | 0 | 0 |

These windows test the vertical routine in isolation. Whether
cartridge play supplies the horizontal, selector and contact links
for every relevant drift remains open.

#### How much does the first eight-probe check buy?

[FirstEight](../Speedrun/FirstEight.lean) tests a weaker model
that needs no contact classification for later room clocks.
Write h for whole pixels past 1,348 at the pipe. For a main room
of at most 576 updates, assume the following only if it finishes
by 573 + h.

* The recorded impact ends in pixels 463–470.
* The entry pixel has already been reached on the preceding
  update, or the linked pipe checks imply this.
* The 21-move recovery includes the five calls in
  `PipeScroll.RecoveryWindow`.
* The first eight drift moves supply `ProbeSeries`, including the
  launch and foot observations above.

The camera and recovery budget then allow only 8 + h drift moves
with at most 207 subpixels of loss or 9 + h with at most 192.
Both force eight rapid moves. The exclusion therefore raises
the main-room bound to **574 + h**. Including the roof gives
**1,049 + h** movement updates for any attempt meeting the
1,051-update deadline. That leaves h at most two. The earliest
frame rule is still open.

At exactly 574 + h, supply the same observations, with the probe
series required only if loss is at most 223. `nextEightWindow`
leaves these possibilities.

| Drift length | Loss in subpixels |
| --- | ---: |
| 9 + h | 224–463 |
| 10 + h | 224–448 |

[NextDrift](../Speedrun/NextDrift.lean) proves the one-pixel cap
throughout either window. Three or more consecutive positive speed
bytes would cost at least 528 subpixels. Two moves gaining at most
32 each would already cost at least 448. Each of those two must
gain at least 17 and all other moves at least 241. Thus a retreat
and a second gain of at most 32 cannot occur together here.

#### Separated advances at the second room clock

[GateSpan](../Speedrun/GateSpan.lean) narrows the impact to pixels
466–468 as a premise and asks for the approach calls only below
pixel 468. With the preceding checks at 574 + h it proves that
two advances must occur at least seven updates apart. The first
either gains at least 33 subpixels or enters pixel 469. The latter
case matters when a nine-move drift starts with two small gains.
The camera and recovery cost force that crossing. Every exit
after the first through the second advance is in pixels 469–482,
even if a move between them goes backwards.

[SpanFlight](../Speedrun/SpanFlight.lean) checks one uninterrupted
descent starting at such an advance. Ordinary entry to pixel 469
and side corrections are checked separately from the foot path.
The launch forces fast gravity for the first four updates under
the launch and rate links. The remaining three may use any dry
rate from 96 through 144. The vertical states must link across
the intervening calls, including any pauses. If a probe enters
the first five pixels of a row, supply either the offset branch
or a landing trace in the height range 117–175. In the latter
case the floor code clears both speed bytes, contradicting the
positive incoming speed required to survive unchanged. Without a
landing the eight offsets contradict the gravity bound.

[SecondSpan](../Speedrun/SecondSpan.lean) combines these checks
with the earlier clock. A landing can interrupt the flight.
The [interruption checks](#interruptions-at-the-second-room-clock)
give alternatives for a new jump or a wall collision. Under these premises
`ContactCode.secondSpan` proves **1,050 + h** movement updates
as a lower bound for attempts meeting the 1,051-update deadline.
This leaves 1,050 or 1,051 at h = 0 and only 1,051 at h = 1.

Counting favourable offsets alone misses a problem. Starting at
rest in row seven with gravity 144, each example below has eight
favourable offsets out of nine if collisions are ignored. The
index starts at zero. Positions and speeds use 1/256 pixel units.

| Initial row offset | Landing index | Packed Y | Incoming speed |
| ---: | ---: | ---: | ---: |
| 3216 | 5 | 33328 | 720 |
| 2352 | 6 | 33184 | 864 |
| 1344 | 7 | 33040 | 1008 |

```sh
nice ionice -c 3 uv run tools/check_span_flight.py "$rom" > /tmp/span.txt
```

This runs the NTSC gravity routine in py65, then the foot routine
at the isolated landing. For each example it tests pixels 468–483
with Down held and released. Both solid tiles ($52 and $23) reset
the speed in all 192 cases. All 96 empty controls preserve it.
An initial fixture with the X page unset read empty space instead
of the intended brick. The fixture now sets page one and checks
both tile reads. These are synthetic states with no movie input.
Their reachability in a full run is unknown.

#### Interruptions at the second room clock

`gateRestart` selects two advances seven to nine moves apart.
The second ends before pixel 479. Unless it ends the drift it
gains at least 65 subpixels or ends two gains of at least 33.
These thresholds account for speed carried from earlier updates.
[NextDrift](../Speedrun/NextDrift.lean) proves that below 528
subpixels of loss a move ending with positive speed byte gains
at most 32, or gains at most 64 after a gain of at most 32.

[RestartEnd](../Speedrun/RestartEnd.lean) uses that fact to
exclude ordinary motion at the later advance when the output
speed links to the drift, or to recovery at release. It also
checks the side path. For a forward foot correction, the
vertical speed must be nonnegative. If Mario landed after the
first advance, at most eight updates of a new jump have elapsed.
The selector and gravity code keep the speed negative even
allowing either selected rate on every update. The ground and
landing paths have the wrong height offset. A head collision
can reverse the speed and needs separate coverage.

[LandingBreak](../Speedrun/LandingBreak.lean) prices the landing
itself. A backwards one-pixel correction costs at least 480
subpixels including the preceding acceleration. Only 463 are
available. A negative horizontal speed at the right wall can
avoid this correction but spends at least 272 subpixels. This
forces **every other drift move** to gain at least 65 and end
with a nonpositive speed byte. The preceding move must therefore
have started with a nonpositive speed byte too, including when
it was the first move after impact.

[LandingMask](../Speedrun/LandingMask.lean) follows that preceding
move. It cannot gain 65 without a forward correction. The wall
handler clears Left in $0490 and resets the speed byte. With
the [mask link](../Speedrun/WallMask.lean), even a controller
pressing Left cannot produce a negative speed on the landing.
[EarlyLanding](../Speedrun/EarlyLanding.lean) derives the position
bounds from the budget for moves two through nine. It needs
the airborne movement and side collision path in the tested
height range, with the preceding movement and mask link only
for a negative result. It places no conditions on a subsequent
head bump. Without the link, `LandingWall` can instead use the
post-bump descent through a forced later advance, with explicit
height and speed bounds.

The proof still needs the local calls and continuity of their
observations. It does not establish that all landings use that
side path or that the mask survives arbitrary intervening code.
The [paired tests](landing-resets.md#changing-the-landing-inputs)
check the significance of the mask and replay new full-game ties.

#### Testing the speed byte in QuickNES

Use stock QuickNES and a second build of the same revision
(`26bb785c9deddb66a17717b21bb4e328f03ade32`) with
`tools/quicknes-mask.patch`. Supply the local roof-eight replay.
Each command records the individual updates.

```sh
nice ionice -c 3 uv run --no-project tools/check_retreat_speed.py \
  "$stock" "$trace" "$rom" replays/roof-eight.fm2 > initial.txt
nice ionice -c 3 uv run --no-project tools/check_retreat_speed.py \
  "$stock" "$trace" "$rom" replays/roof-eight.fm2 --seed-start 64 > fresh.txt
```

Each batch branches after move 49, replays the original suffix as
a control and runs 64 generated suffixes for 150 frames each.
Half sample A, B, left and right uniformly, including conflicting
directions. The rest favour running right. Every pre- and post-frame
RAM snapshot agreed between builds. The original control repeats
in the two batches.

| Seeds plus control | Updates | Coasting | Stale on coast | Forward pushes | Mismatches |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0–63 | 9,750 | 2,240 | 25 | 5 | 0 |
| 64–127 | 9,750 | 2,156 | 15 | 5 | 0 |

The first batch suggested checking that each forward correction
involves one wall call at non-positive speed and adds exactly 256
to the raw displacement. Both the rerun and the fresh batch passed.
All three falling forces occurred in both batches. This tests local
links from one starting state. It cannot establish coverage of
earlier routes or the opening before the fork.

#### Medium jumps with fractional launch height

When the approach is unknown, `FloorSpan` can instead use two
probes from the same falling band. Allow a launch at a multiple
of 16 pixels with any fractional part. With first downward speed
v and gravity at least 96, seven further updates cover at least
2,016 + 7v subpixels whenever the pair fits in eleven pixels.
[MediumFlight.eight](../Speedrun/MediumFlight.lean) leaves exactly
the following possibilities under the medium jump history.

| Launch pixels below row top | v | Launch fraction | Hold | First probe age |
| ---: | ---: | ---: | ---: | ---: |
| 32 | 62 | 0–131 | 1 | 12 |
| 48 | 80 | 0–183 | 8 | 17 |
| 64 | 32 | 0–79 | 16 | 22 |
| 64 | 62 | 0–233 | 17 | 23 |
| 64 | 92 | 202–255 | 18 | 24 |

[EightPhase.realised](../Speedrun/TerminalFlight.lean) checks
both endpoints of every range in the executable jump model,
then proves all intermediate fractions work. The last two
columns give witnesses. This only establishes vertical feasibility.
For release at 477, this argument needs evidence excluding the
five cases. For 478 or deeper, the required ninth reset would
need v ≤ 15 and all five speeds are too high.

#### Checking the skid exception

[ResetBrake](../Speedrun/ResetBrake.lean) handles the four-move
exception under stronger recovery evidence. Use 24 recovery moves
with the five late calls, or 21 with the calls and stationary pipe
pixel. Require a low final speed and impact in pixels 466–468.
For release at or beyond 477, the shortfall from 256k is at most
911. The first four retained moves cost at least 720, leaving at
most 191. A subsequent move gaining at most 64 would cost 192.
Thus the next reset gains more than 64 and the move before it
must also gain more than 64. Its incoming packed speed at the
reset is at least 1,280.

The exception needs impact on tick 201 with release on tick 212
at X = 122,112–122,159 or tick 213 at X = 122,224–122,415.
Only four or five positive moves can precede this reset, with
packed speed at most 2,415. With the pipe evidence, exactly four
are possible, the speed is at most 1,999 and the reset must gain
at least 161. At that reset, a velocity link across animation
rules out braking fast enough. Alternatively, supply the checked
side and foot branches plus the link that a grounded move probes
at vertical offset 0–4 or while rising. The side probes rule out
a forward side correction in the required region. The foot branch
requires offset 5–15 and nonnegative vertical velocity. Hence the
move is airborne and cannot use a ground skid to reset speed.

The QuickNES prefix test above also accepts HappyLee's warped FM2.
From frame 6,783 the same 273 trials produced 340 counted resets
across 131 trials, versus none from Maru. Three HappyLee trials
and 84 Maru trials had a four-move exception somewhere in the
16 updates. The count inequality passed on all eligible prefixes
of lengths 1–15 (4,093 and 3,380 respectively). Neither sample
exercised the potential high-speed skid.

Run `uv run tools/check_reset_skid.py MASK_CORE ROM MARU_FM2`
with the QuickNES mask patch to exercise prescribed speed bytes
5–9 (packed values 1,280, 1,999 and 2,415). The checker restores
the frame 6,783 map, sets the player on one of four floors or six
pixels below it and tests both the saved previous A button and
a cleared previous A. The latter allows a fresh jump. All 15,360
original observations reproduced when the grid was doubled.

| Initial offset | Motion | Exits at pixels 463–478 | Large resets there |
| ---: | --- | ---: | ---: |
| 0 | Ground | 10,800 | 0 |
| 0 | Air | 3,792 | 0 |
| 6 | Ground | 11,304 | 3,384 |
| 6 | Air | 3,648 | 0 |

The other 1,176 exits were outside that interval, including 432
large resets from aligned ground motion. The off-grid controls
demonstrate why the alignment condition matters. These synthetic
states need not be reachable from power-on.

#### Deriving ground alignment from the previous landing

[GroundLink](../Speedrun/GroundLink.lean) gives a second way to
supply the grounded part of `SkidProbe`. Starting at the previous
background check, `ModePath.Entry` establishes a nonzero movement
state at `$DD0A`. At the next ordinary ground dispatch, states 1
and 2 would have selected an airborne routine. The audited writes
between the collision return and dispatch preserve the mode, so
the previous collision path must have changed it to zero.

[GroundSnap](../Speedrun/GroundSnap.lean) checks which stores can
do that. The ordinary landing masks the pixel height at `$DD47`,
preserves the resulting alignment through the pipe helper and
clears both vertical speed bytes before clearing the mode. The
remaining writes preserve the relevant bytes through ground
movement. From player control at `$B12E`, the path to the next
foot probe preserves height since vertical speed is zero. Thus
the pixel offset is zero, though the fractional part can survive.

The trace still needs to account for the intervening writes,
match the local routines and account for the spring branch.
A nonzero spring flag at `$DD32` can skip the mask and reach
`$DD5A` directly. [Spring](../Speedrun/Spring.lean) derives the
ordinary branch from seeing `$BF09` reach `$BF0E` in the preceding
horizontal movement, even when the speed byte is zero.
`GroundSnap.Path.fromMove` uses the RAM writes from there up to
`$DD32`. The only direct write sites for the flag in the NTSC PRG
are `$B8FF`, `$B91A` and `$DED9`. The trace excludes those sites
and bounds indexed and indirect writes. Run
`uv run tools/prove_accel.py --gap ROM` for the write audit and
`uv run tools/prove_accel.py --foot-route ROM` for the two branches.
Coverage of those trace conditions remains open.

Run `uv run tools/check_ground_trace.py MASK_CORE GAP_CORE ROM FM2`
with the two patched QuickNES cores. For each movie, branch at
frame 6,783 for 24 updates using the original inputs, all 16 held
masks and 32 sequences with seeds 420240–420271. The cores agreed
on RAM and shared events across all 2,352 updates.

| Starting movie | Ground | Air | Air at offset ≥ 5 | Audited writes |
| --- | ---: | ---: | ---: | ---: |
| Maru | 56 | 1,120 | 790 | 18,098 |
| HappyLee warped | 343 | 833 | 643 | 130,747 |

All 399 ground updates followed the expected landing sequence
with aligned height and zero vertical speed at both the mode
clear and the next foot probe. Lean accepted the observed store
addresses and indices. The test rejects injected errors in either
speed byte.

Repeating with `--first-seed 420272` reproduced the original and
held controls exactly. The 1,536 fresh updates included six ground
updates from Maru and 77 from HappyLee, all passing. Across the
482 ground updates, 163 had a zero speed byte at `$BF09`. Lean
checked the observed store cases for 32,412 explicit internal RAM
writes before the spring test. The flag was clear at the foot
probe, height store, mode clear and frame boundary. Both first
updates were airborne, so the initial frame was never needed as
a ground predecessor. These branches share two prefixes and do
not exhaust the reachable states.

#### Counting from the first wall reset

[CornerReset](../Speedrun/CornerReset.lean) accepts every launch
speed in the ordinary movement model at X < 476. The first move
either stops rising or has raw X < 472. In the latter case the
side handler clears positive speed unless a pickup bypasses it.
The pickup can occur only on the lowest launch. If it happens
first, the next rising move must reach the wall handler. A
speed byte of 40 gives at most 640 subpixels before correction
and 384 after the wall, so either reset leaves X < 474.

Count four more moves from that reset. Four ordinary retreats
cost at least 1,088 subpixels relative to a pixel per move. A
pickup after the reset can save at most 48. From the highest
launch the fifth move can clear the wall. Here the first three
retreats after reset cost at least 816, and a last gain of at
most 32 costs another 224. This last bound needs a side trace
or ordinary rising foot evidence only for a forward correction.
The common lower bound is **1,040 subpixels**. If the rise ends
earlier, follow the resulting lower state or top landing.

[ResetWalk](../Speedrun/DriftEntry.lean) starts from a lower
state just after the last crossing and uses ordinary lower
updates or these jumps. The 640-subpixel movement limit in
`FourTwo.Contender` still applies. If three moves after the
reset are still rising and four moves fit before release,
`OuterProgress` bounds total progress in the prefix from the
crossing through the reset plus the suffix after the four moves
through release. Together they may gain 16 subpixels more than
one pixel per update. Subtracting 16 from 1,040 still exhausts
the budget. The old individual cap implies this condition.
The linked calls below suffice too. Establishing the trace
conditions for every competitive run remains open.

Run `uv run tools/check_corner_reset.py CORE ROM MARU_FM2` with
and without `--allow-bursts`. The grid crosses 81 speed bytes
from −40 to 40 with three launch rows, eight positions, two
directions, both coin states, four jump profiles and two speeds
after collision. With X 469, Y 144, launch speed −4 and
horizontal byte 33, the first side collision leaves X 470
plus 16 subpixels. This violates the old cap by 16.

Of 62,208 synthetic starts, 11,320 exceeded the individual cap.
Continuing these cases gave 9,992 stops, 664 recrossings and
664 complete windows. Across the unrestricted sweep of 123,688
paired calls, 8,968 windows completed and the smallest loss
was 1,088. The tests prescribe horizontal bytes, including
combinations that may be unreachable. They check local movement
and collisions. They cannot check the outside progress condition
without a full drift or establish that the controller can
produce a cap violation.

Thus the covered far releases are either above the wall (Y ≤ 112
or rising through Y 113–119) or in the lower rows. The upper case
contradicts a descending foot release. For a side release the
left probes at X 478–482 pass at Y 72–119 on the specified map.
This part still requires the lower height bound and the side
trace. The lower case proceeds to the recovery proof.

Use `tools/prove_accel.py --drift-entry` with the World ROM to
check the additional empty probes. Run
`uv run tools/check_drift_entry.py CORE ROM MARU_FM2` to print
the synthetic observations. With the same QuickNES map as below,
all 4,320 downward checks at Y 113–116 snapped to 112. None of
6,300 rising checks at Y 113–119 advanced. All 120 side controls
at Y 120 advanced, as did 48 direct foot controls from X 468.
Another 8,220 calls were recorded without those assertions.
At each lower surface we checked both jump speeds, coin states,
directions and three horizontal speed bytes. All 216 takeoffs
at X 469–471 retained negative vertical speed. All 216 at
X 472–474 lost it. These are individual background calls, so
the tests do not establish eight consecutive free updates or
coverage of all controller histories.

### Checking the last forward foot push

[ReleaseFoot](../Speedrun/ReleaseFoot.lean) gives a second way to
supply the starting state for the descent proof. The timing bounds
put release in pixels 474–483. For a forward foot correction, the
empty rows and the foot offset test restrict Y to 117–175 with
offset at least five. The foot path requires non-negative vertical
speed. The correction clears the horizontal speed byte, leaving
0–255 units of fractional velocity.

The World ROM check with `--foot-route` verifies the entry mode
update, both probes, the path to the correction and the offset
code. [ModePath](../Speedrun/ModePath.lean) proves that $1D
survives the path from $DC86 through $DCF6 to $DD0A. The two
segments meet at the actual RAM supplied to the foot probes.
Calls have matched returns and omit stack traffic. Both branch
directions are allowed. A block bump at $BCED requires a valid
block slot and a register trace. The index analysis propagates
the load of 5 at $BDDF to the store at $B920. Even an index up
to 5 keeps the destination below $1D. Older results taking raw
`BlockWrites.Trace` evidence directly now require that tighter
index bound at this one store.

The proof still needs the previous vertical move and support
bounds, the map and trace links, and the separate ROM contracts
for the wall, gravity, probes, sign and empty geometry. It does
not establish that every final push comes from the feet.

Run `uv run tools/check_release.py CORE ROM MARU_FM2` to print
each observation. On the QuickNES frame 6783 map, py65 ran the
World background routine from $DC64 on 101,760 synthetic inputs.
We varied X from 473 to 482, Y from 75 to 180, horizontal speed
from −1 to 1, vertical speed over −4, 0, 1 and 4, mode over 0–3
and coin presence, facing left. All 25,312 forward foot pushes
met the bounds. The 6,880 forward side pushes started at X ≥ 478
in this grid. The other 69,568 cases made no forward push.
Of these cases, 98,688 reached all three mode checkpoints and
all preserved $1D. These tests share one map and do not imply
reachability. None visited $B920. A separate five-instruction
test from $BDDF wrote $2F to $1B for all 256 incoming X values.
Changing the immediate to 7 wrote $2F to $1D in every case.
The Lean index check rejects that change as well.

### Checking a forward side push

[ReleaseSide](../Speedrun/ReleaseSide.lean) covers an alternative
to the last foot push. The same impact and timing bounds apply.
A forward correction gains one pixel and clears the speed byte.
Before raw X 478, the left probes pass on the specified map for
Y 72–183. A later correction on the right cannot push forward.
Thus a forward side push must leave X at least 479. The proof
needs the left probe trace only before that boundary. At Y ≥ 168
this map assumes the coin cell is clear.

This bound separates two cases.

* An uninterrupted top descent with the span evidence stays
  below X 477. The span can instead end just before landing.
  Trace any attempted crossing during landing, waiting and the
  next ordinary jump. The top landing argument below
  keeps X below 477 as well. A jump lasting fourteen updates
  needs the empty rows down to Y 72. For example the fast class
  with hold 13 reaches 18,488 subpixels on update 14.
* A lower snap puts Mario at 144, 160 or 176. The same lower
  recovery proof as for a foot push applies. For a free arrival
  at Y 128–180 from a launch at Y ≤ 128, Lean derives non-negative
  speed. A still-rising jump would have moved strictly above its
  launch surface. The projection must link this free flight to
  the snap or airborne state. A snap to 128 needs the top landing
  evidence. Earlier lower jumps can use the lower update model.

The original synthetic grid has 6,880 forward side pushes.
With `uv run tools/check_release.py --side CORE ROM MARU_FM2`,
the same map gives 225,792 additional cases over X 462–482,
Y 72–183 and vertical speeds −5, −1, 2 and 3. Both grids cover
the same three horizontal speeds, four modes and two coin states.
All forward side pushes began at X ≥ 478 and cleared the speed
byte. Each observation is one background call.

| Exit state | Original | Additional |
| --- | ---: | ---: |
| Grounded at 128 | 1,280 | 960 |
| Grounded at 144, 160 or 176 | 3,840 | 2,880 |
| Rising at Y < 128 | 480 | 960 |
| Rising at Y ≥ 128 | 1,280 | 2,560 |

The last row shows why a history is needed. Setting raw X 478,
Y 128, mode 1 and vertical speed −4 by hand allows a side exit
at X 479 with those vertical fields unchanged. The free arrival
proof rules out that history from a launch at Y ≤ 128. We still
need to show that all competitive controller histories fit one
of the modelled cases.

### Coin pickup on a recovery move

[CoinPassage](../Speedrun/CoinPassage.lean) permits a skipped
foot or landing check below X 477 on a moving entry that stays
in the lower region. Such skips must be separated by an ordinary
update. A skip cannot be the second move of the pair after a
landing. If it is the first move, the second advances at most
176 subpixels, keeping X below 478. In the landing case trace
the side check through the wall return. The left probes pass,
the direction stays Right and the collision clears positive speed.
The intervening tile and RAM links remain trace assumptions.

Run the local collision check with the World ROM, the stock
QuickNES core and Maru movie described above.

```sh
nice ionice -c 3 uv run tools/check_wall_descent.py "$core" "$rom" "$maru" > /tmp/wall-descent.txt
```

The map comes from frame 6783. The 16,296 initial py65 calls
vary X 474–487, Y 117–180, horizontal speed bytes 1, 11 and 40,
vertical speeds 0, 1 and 4 and coin presence. Two relaunch
cases at Y 123 and 124 use speeds −5 and −4. All 120 relaunches
at X 478–487 retained speed, providing an out-of-range control.

With the coin still present, 297 foot corrections and 135 snaps
were skipped at X 474–476 and Y 160–175. The coin disappeared.
For each of the 432 cases, keep the resulting map and supply X
increments 0 and 1 and Y increments 0 through 5. All **5,184**
follow-up calls cleared horizontal speed, with 3,564 foot and
1,620 side corrections. These synthetic calls vary several inputs
independently of physics. They test local branches and do not
establish controller reachability or complete trace coverage.

### Which side of X = 478?

The top row admits another outcome. With the small-player probe
index and the map bytes in [TopSide.lean](../Speedrun/TopSide.lean),
the NTSC side code at heights 120–132 selects a right wall at
X = 473–477. The proof checks all 65 pixel combinations and leaves
the facing and movement state free. At X = 478 this conclusion can
fail. A jump can retain speed without landing again.

For a single falling band, nine advancing ticks require a vertical
speed v of 0–15 subpixels per tick at the first advance. Over eight
intervals the downward displacement is at least 2,688 + 8v subpixels.
The first height relative to the row must therefore be at least
1,280 and strictly below 1,408 − 8v.

[MediumFlight.lean](../Speedrun/MediumFlight.lean) now allows any
integer launch pixel. It adds the incoming speed to Y, starting at
−1,024, with any number of +30 updates before switching to +96.
Induction and kernel enumeration leave only two possibilities
relative to the row top.

| Launch pixel | Initial probe height in subpixels | Initial downward speed |
| ---: | ---: | ---: |
| 74 | 1,340 | 8 |
| 75 | 1,312 | 2 |

The first row starts at Y = 112. Even here the launch would have
to be at Y = 186 or 187, below the usual floor at Y = 176. The
kernel checked that both exceptions really give nine descending
probes in Y = 117–127 in the vertical model alone. They use holds
of 28 and 31 and start at updates 30 and 32 respectively. Neither
example establishes that Mario can launch there or gain nine pixels.

### The last crossing of X = 469

[TerminalFall.lean](../Speedrun/TerminalFall.lean) permits arbitrary
earlier changes of row, landings and relaunches. Start at the last
position below 469 before release. At most fifteen updates remain.
If release reaches 477, the one-pixel cap requires two advances
at least eight updates apart, the first at this last crossing.

Assume that advances are descending foot probes in the four wall
bands and that the fall continues between those two advances.
The first change of row must hit offsets 0–4 because integer Y
increases by at most five. This must be a non-advancing update.
Its exit pixel is at least 469 by the choice of crossing and below
483 since at most fourteen moves have elapsed. Given the landing
trace described above, the ROM clears vertical speed there. The
continuing fall requires positive speed. This leaves one row,
where the eight-pixel bound forces release strictly before 477.

[TerminalFlight.lean](../Speedrun/TerminalFlight.lean) derives the
fall inequalities and the phase condition from the existing jump
model for all three classes, hold lengths 1–32, any initial delay
and integer launch Y at most 185. The proof allows the fractional
overshoot of the fast jump. Horizontal caps, advancing probe
locations and the landing observations still need separate evidence.
An interrupted fall after the last crossing can evade this argument.

For impacts from pixel 466 onwards, a release before 477 forces
recovery move two into pixels 474–477 with packed speed at least
256. Otherwise the first two moves gain at most 32 subpixels and
the next thirteen at most 2,528. Together they gain only ten
pixels, too little for the camera. This calculation no longer
needs the room deadline. The top side probe or a covered foot
correction on move two therefore excludes the candidate.
`secondRooms` accepts either descent argument, the fast-pair
argument or the existing protection proof for each contender.

### What a faster direct run would need

[AnyPercent.fasterFour](../Speedrun/FasterFour.lean) assumes the
direct route, the other splits' coverage, the 1-2 tunnel and 8-4
castle models, a 4-2 search and opening, and a link from each
unprotected contender to an impact at pixel 466–468 and 27
recovery calls. It leaves the vertical and collision coverage open.
An axe time below 17,865 then requires a 4-2 split below 1,891
and exactly one episode. The same episode must meet all of these
conditions.

* A qualifying airborne pair inside the wall escapes the landing
  classification and neither move has a covered foot correction.
* If recovery move two has a covered foot or top side contact,
  release reaches at least 477 and the final descent argument fails.
* If move two ends with packed speed at most 255, release reaches
  at least 477 after eleven drift ticks with at most 192 subpixels
  lost from the one-pixel-per-tick allowance.

The private `--walls` check instantiates `excludeTopTerminal` with
the NTSC PRG. The whole-run theorem is parametric in the code
certificates. It does not establish that all cartridge executions
project to the assumed movement traces.


### QuickNES controls for the boundary

Use the instrumented core described above. The movie supplies the
map at frame 6783. Each case restores that snapshot, prescribes RAM
and runs two updates. The second update varies A and Right. The
original exploratory sweep used speed bytes 1, 3 and 10 with
fraction 255. The follow-up added byte 2 with fraction 128 so that
the first speed could meet both the lower and upper bounds for move
one. Two fresh runs produced identical individual rows.

```sh
nice ionice -c 3 uv run --no-project tools/check_air_pair.py "$core" "$rom" "$maru" > /tmp/pairs.txt
nice ionice -c 3 uv run --no-project tools/prove_accel.py --skid "$rom"
```

| Landing Y | Immediate jumps | Positive speed byte after jump | Ground controls with positive speed byte |
| ---: | ---: | ---: | ---: |
| 128 | 560 | 400 | 200 / 560 |
| 144 | 1,120 | 0 | 400 / 1,120 |
| 160 | 1,120 | 0 | 400 / 1,120 |
| 176 | 1,120 | 0 | 400 / 1,120 |

None of the 3,920 jumps landed again on move two. Exactly 50 cases
met the first-pair thresholds and the move-one speed cap. All had
Y = 128 after landing, X = 478–487 and Right on the jump. For
example X = 478 gave packed speeds 640 and 1,056. These are
prescribed states. The test cannot establish whether a controller
sequence reaches any of them with the required camera lead.


### Interrupted descents

[interruptedRooms](../Speedrun/InterruptedRooms.lean) accepts two
additional ways of excluding a contender. The lower landing case
uses the same 27 recovery calls as the required airborne pair. The
top landing case requires no detailed calls after release. Both
retain the abstract 21-update recovery trace in `Contender`.

In the same file, `AnyPercent.fasterUncovered` leaves the 4-2
search open and keeps the other direct splits. With the opening
trace and the stated code contracts, an axe before 17,865 requires
one contact episode and a 4-2 split below 1,891. A single contender
must evade all four tests, including both kinds of interrupted
descent. Its gain in whole pixels from impact through recovery move
15 must be at least the pipe-entry X pixel minus 1,327. At pixel
1,348 that costs 21 pixels, and overshooting the pipe by a pixel
costs another pixel of gain. This implication assumes neither an
impact range nor a detailed recovery sequence. A missing trace
can itself prevent classification.

[AnyPercent.openFourBound](../Speedrun/InterruptedRooms.lean)
adds direct runs with an unclassified 4-2 search to the global
model. Across this larger set the axe bound is 17,844, and only
the target world order can tie or beat 17,865. This uses the
initial 50-update movement window, the camera requirement, the
minimum loss per contact and the final six braking updates. It
keeps the abstract recovery bounds, roof and other split models.
It needs neither detailed opening evidence nor collision contracts.

With the opening trace, `AnyPercent.earlierCard`
limits the possible saving to one frame rule. The main room needs
at least 572 updates. Let h be the number of whole pixels past
1,348 at entry, k the number of drift updates and n the room time.
The maximum recovery gain through move 15 is 3,280 subpixels.
Including the impact fraction, that requires k ≥ 8 + h. With the
opening and brake costs, `pipeBudget` gives

```
384 k + slip + (x n − 1348 × 256) + 640 (576 − n) ≤ 6048
h + (576 − n) ≤ 4
```

Thus the 4-2 movement total including the roof must be 1,047–1,051
updates in a faster direct run. The only possible enabled tick
is 1,866 before four frames of lag. This gives an axe lower bound
of 17,844 in this relaxation. That number happens to coincide with
the separate last-input result. It does not establish a playable
earlier axe.

### Scroll after pipe entry

[PipeCarry](../Speedrun/PipeCarry.lean) strengthens `globalContact`.
Charging only the first five braking moves gives a bound on the
position one tick before entry, without extra assumptions.

```
384 k + slip + (x (n−1) − 1348 × 256) + 640 (576 − n) ≤ 5808
```

The old bound gives k ≤ 15. Even granting the full 3,280 subpixels
of recovery, the camera origin must be at least 1,209 if the lead
at entry is bounded by 111 plus the whole-pixel gain from impact
to recovery move 15. Assume that crossing a pixel on the final
movement causes eight subsequent positive scroll updates. This
would take the origin to at least 1,217, contradicting the
[parser bound](#how-far-can-the-camera-go) given its service and
retention assumptions. Thus the previous position already has to
reach pixel 1,348 + h. This reduces the budget for drift, slip
and whole-pixel overshoot from 6,048 to 5,808 subpixels.

### Deriving the scroll increment from the cartridge

[PipeScroll](../Speedrun/PipeScroll.lean) gives another way to
discharge the scroll condition. The private
[ROM check](../tools/pipe-scroll.lean.in) uses the same cartridge
as the parser check. It follows both calls to $BF09 at $B366 and
$B3B3 through the store to $06FF. Under the six-step brake bound
the last step advances at most 240 subpixels. If it crosses a whole
pixel, the accumulator saved by either caller must be exactly one.
A spring bypass cannot supply that movement.

The vertical pipe routine starts at $B1E5. It calls $B200 to change
Y, then $AF93 to add platform displacement to $06FF and select the
scroll amount. Lean checks both camera writes through $AFE2,
including the carry from $071C to $071A. With zero platform offset,
zero lock and zero side timer, a saved step of one advances the
origin by one and leaves $06FF equal to one. While the warp is
retained the origin is at most 1,216. A player at or beyond 1,348
therefore clears the screen-position threshold of 80.

The remaining obligations are explicit in `PipeScroll.Trace`.
They include the camera lead on entry and the retained parser
history, an uninterrupted horizontal call linked to the first
vertical call, eight vertical calls with linked origin and step
bytes, the three zero fields and a saved screen byte at least as
large as the player's relative X. A first crossing of 1,216 needs
a parser observation with the stated record and slot conditions.
An intervening correction, platform, lock or later write could
break these links. The proof derives the eight increments under
these conditions without assuming a positive scroll rate.

### Tightening the global clock

[PipeRecovery](../Speedrun/PipeRecovery.lean) combines this result
with five horizontal calls at recovery indices 14–18. These are
the same calls used to price the longer recovery. Here only the
first 21 recovery updates are needed. Regardless of the facing
on update 16, moves 16–21 cost at least 1,056 subpixels relative
to full speed. Together with the 3,280 bound on the first 15
moves this gives a cost of at least 7,376. The first five braking
moves cost another 1,536 before the pipe pixel must be reached.

```
384 k + slip + 640 (576 − n) + 256 h ≤ 5568
```

Since k ≥ 8 + h, this forces **n ≥ 573 + h**. Thus the 4-2
movement total in a faster run with both traces is **1,048–1,051**.
Also k ≤ 14 and slip ≤ 975. At slip ≥ 896 only n = 576,
h = 0 and k = 11 or 12 survive. These conclusions apply to the
same contact as `globalContact`. The wider search without the two
traces still allows 1,047.

With the earlier `Approach` hypotheses and a one-pixel cap on
each drift update, impact before X = 468 requires n ≥ 574 + h.
Before 467.25 it requires n ≥ 575 + h, and before 466.1875 it
requires n ≥ 576 + h. At n = 573 + h an impact below 469 must
therefore hit pixel 468 on move 201. The remaining possibilities
are k = 8 + h with slip at most 207 or k = 9 + h with slip at
most 47 and impact X at least 120,016 subpixels.

### Ruling out a second recovery reset

[PipeReset](../Speedrun/PipeReset.lean) now covers a reset on the
second move without any description of the preceding drift
collisions. Supply either the stationary pipe pixel directly or
the cartridge trace above. Assume a 21-move recovery trace with
packed speed at most 255 after the second move. Then the first
two moves advance by at most 32 subpixels in total, and the
camera requires at least eleven whole pixels during drift.

For such a gain, `SecondSlow` also requires the recovery trace
through move 26 and the five late motion calls relative to the
reset. Assume move 26 finishes before the six braking moves.
The table gives minimum losses in subpixels relative to 640 per
update. The last line charges the full final update because the
pipe pixel must already be reached before it.

| Interval | Loss |
| --- | ---: |
| Opening through pre-impact, including initial X credit | 8,176 |
| Impact | 256 |
| At least eleven drift moves | 4,224 |
| First two recovery moves | 1,248 |
| Following 24 recovery moves | 7,520 |
| First five braking moves | 1,536 |
| Final update | 640 |
| **Total** | **23,600** |

The 576-tick budget is 23,552, a shortfall of **48 subpixels**.
Under these assumptions `classifiedMinimum` can accept this case
at any impact location. For `SecondFoot` the existing foot checks
and first-wall timing supply the reset and room-length conditions.
The other classification options remain available without the pipe
trace. An unrestricted earlier run still has to evade all applicable
certificates.

The shorter `ResetWindow` certificates use the same five motion
calls. They require fewer ordinary recovery steps before braking.
For each row, the minimum loss includes all the other intervals
above, and assumes the minimum eleven drift moves.

| Recovery moves observed | Minimum loss | Remaining budget |
| ---: | ---: | ---: |
| 23 | 23,456 | 96 |
| 24 | 23,536 | 16 |
| 25 | 23,584 | −32 |
| 26 | 23,600 | −48 |

Thus 25 moves suffice anywhere in the room. For 23 or 24 moves,
`shortReset` forces exactly 576 ticks and eleven drift moves.
At the first wall, assume the impact ends below pixel 469. An
impact on move 201 or later costs at least 145 extra subpixels
to stay below that pixel. An earlier impact lands below pixel
468 by the opening bound. If each drift step advances at most
one pixel and the first advances at most 32 subpixels there,
the drift loses at least 224 extra subpixels. This also misses
the deadline. The 32 bound can come from `Approach.first` under
its movement, wall and clear-feet assumptions. The proof does
not establish those assumptions for every cartridge execution.

### Second resets with only 21 recovery moves

`SecondClock` first uses the camera, room and pipe budgets, opening
and 21 recovery moves with packed speed at most 255 after move two.
The finish must be at update 575 or 576. Eleven drift moves require
entry at pixel 1348 and an impact fraction at least slip + 16.
Twelve require update 576 and leave at most 352 for slip plus the
subpixel distance past pixel 1348. With `BurstSteps` and initial
packed speed at most 255, neither case allows a retreat over 96.

With stationary pipe entry, the approach and clear-feet hypotheses,
impact below pixel 469 and a one-pixel cap on drift moves,
`SecondClock.firstWall` forces a = 200 and b = 212. Impact ends
at pixel 468 and release at pixel 479, both with fraction 16–255.

To probe the release interval independently of the vertical proof,
run the following with a QuickNES core, the World ROM archive and
HappyLee's warped FM2.

```sh
nice ionice -c 3 uv run --no-project tools/check_second_clock.py "$core" "$rom" "$happy" > /tmp/second-clock.txt
```

From frame 6783, the replay fraction is 112. The other fourteen
multiples of 16 from 16 to 240 are synthetic RAM edits. Each uses
the same replay suffix, 16 held pads and 64 seeded streams
(420400–420463). The unchanged replay matches full RAM for 32
updates. All 13,365 drift updates passed the movement checks.
After eleven moves the largest positions were 121568 for replay
inputs, 120864 for held pads and 120816 for seeded streams.
All fell short of 122640. These paired trials share one starting
state and do not establish that the interval is unreachable.

The Python acceleration check previously passed numeric facing
bytes to a helper expecting L or R. After conversion and boundary
tests, all 8,736 updates in the two 273-branch, 16-update sweeps
(Maru and HappyLee) also passed. Lean uses numeric facing directly.

`RapidReset.excluded` now needs vertical evidence only for clocks
surviving the first calculation. It uses the
ten-step contact evidence described under “Ten rapid advances
without a prescribed jump”, an impact in pixels 463–468 and the
one-pixel drift cap. The reset may come from a speed observation
or from the second foot contact in the narrower first-wall band.

After a reset on move two, the first two moves gain at most 32
subpixels together. The next thirteen gain at most 2,512, and the
next nineteen starting at the same reset cost at least 6,976.
So the camera needs at least eleven drift moves. The 21 moves
cost at least 8,224, leaving at most twelve drift moves. The
contact proof rules out ten consecutive advances of at least 33.
This forces a drift loss of at least 224 relative to one pixel
per update.

* With twelve moves, the loss through recovery reaches at least
  21,488. A stationary pipe pixel allows only 21,376. Alternatively,
  the impact must be below pixel 467¼, where the approach proof
  costs at least 704 of the 352 remaining drift subpixels.
* With eleven moves, `rapidBoundary` puts the impact fraction
  in 240–255 and the release fraction in 16–31. The camera check
  then needs at least 2,529 subpixels after release. This excludes
  a grounded start with the ordinary leftward movement direction.
  In the remaining case the thirteen moves after the reset must
  gain at least 2,497. Pairing moves six and seven of those
  thirteen forces their third and fifth speed bytes to reach six
  and nine. Working backwards puts the reset speed in 248–255
  and the next packed speed at 704 or above, facing away from Right.

For the airborne third call, `ResetSelection` links the saved
magnitude at $0700 through two calls with raw speed magnitudes
below 25. A third speed of 704 requires a saved magnitude of at
least 25 at the airborne selector. The ROM can preserve that
value through both calls only by coasting on neutral input, which
cannot produce the first speed of at least 512 from at most 255.

For the grounded third call, acceleration requires filtered Right.
Raw Right sets the facing to Right. With both directions pressed,
`ResetGround` now accepts either input speed at most 247 or an
adder at most 448. Either keeps the output below 704.

`GroundSelection` provides a second way to check this case without
assuming that opposing inputs clear velocity. At the selector
($b51c), an adder above 448 requires the doubled run rate. With
both directions pressed, the stored movement direction must then
be 3, facing must differ from 3, and B or the run timer must be
active. The following argument excludes direction 3 when the
direction and motion observations are linked.

* The first speed of at least 512 has a nonzero high byte. The
  direction update at $b141 therefore writes 1 or 2.
* If the second move's animation at $b58f changes that direction
  to 3, it clears both velocity bytes. Starting at zero, coasting
  leaves zero and every friction table and filtered button pair
  leaves a low byte at most 228. The required 248–255 is impossible
  if the collision preserves the low byte.
* The second direction update can preserve its input or write 1
  or 2. It cannot introduce 3.

#### Which bytes survive wall contact?

`WallBytes.keep` preserves the movement direction ($45), velocity
fraction ($0705) and saved magnitude ($0700) from the scroll call
at $b14c to return from $df4b. This includes the screen clamp,
ordinary background helpers and the block-object handler. The two
new protected addresses are checked against the whole allowed
index range at each store. Two negative controls redirect the
store at $af9a to $0705 and $0700. Both fail the scroll certificate.

`MotionWall.project` connects motion and the direction update to
this trace using the same RAM at adjacent call boundaries. A
grounded reset can now supply this path instead of assuming the
velocity fraction survived contact. For the airborne case,
`SlowReport.read` allows the saved magnitude to be observed after
the collision while testing the speed before contact.

This covers a transfer from the head probe to the wall handler.
It still requires the path and call observations, ordinary physics
and the indexed-store bounds in `BlockWrites`, including page 5
for the indirect block-buffer write. It does not derive those
observations or every intervening frame from power-on.

To check both selector exclusions and wall preservation against
the supplied NTSC cartridge, run

```sh
nice ionice -c 3 uv run --no-project tools/prove_accel.py --reset "$rom"
```

For a separate emulator check, rebuild QuickNES with the updated
`tools/quicknes-mask.patch` as described above. The new log records
the three bytes before each instruction. Run

```sh
nice ionice -c 3 uv run --no-project tools/check_wall_bytes.py \
  "$src/quicknes_libretro.so" "$rom" "$maru" > /tmp/wall-byte-empty.txt
```

The 12,288 prescribed cases share Maru's frame 6783 map. They
cross pixels 473–480, six speed bytes, four velocity fractions,
two facings, two movement modes and all 16 combinations of A, B,
Left and Right. Every case reached $df8a and preserved the three
bytes from $b14c. In 7,200 cases a nonzero high velocity byte
became zero. The log saw 2 directions, 25 fractions and 11 saved
magnitudes. These are synthetic initial states, with no claim of
reachability. Moving to Y = 64 still triggered contact on the
first neutral control. Clearing the block buffer instead gave
16 misses across all pads at pixel 476. Repeating the original
grid with those controls gave identical observations.

### Pipe scroll checks

To test scroll persistence, vary A, B, Left and Right independently
on the three updates starting seven frames before Down. Keep the
rest of the inputs unchanged. Record all 4,096 triples per prefix,
including misses. Count only transitions from task 8 to task 3 at
the specified frame with destination (47, 0). The prefixes share
inputs. The counts describe this sweep only.

| Prefix | Other | Positive pixel step | Of those at 1,216 | Stationary at 1,216 |
| --- | ---: | ---: | ---: | ---: |
| HappyLee | 3,918 | 170 | 110 | 8 |
| Delay | 3,892 | 172 | 104 | 32 |
| Maru | 3,996 | 92 | 32 | 8 |

All 434 positive cases scrolled on every checked update. At 1,216
all 246 positive cases changed destination to (66, 8) while the 48
stationary controls retained (47, 0). Of those 246, 205 advanced
one pixel on entry and 41 advanced two, outside the final brake
bound. For all 482 entries, post-frame RAM agreed with the saved
step, constant player X, relative screen X, three zero fields and
the pipe timer counting from 48 to 40. A repeat produced identical
rows. These are frame boundaries, not instruction-level traces.

The separate py65 test starts from synthetic RAM and registers.
All 4,096 combinations of fraction and speed byte 0–15 per caller
matched the position and displacement computation. Of 65,536
displacement and screen-byte pairs, 22,528 advanced the camera.
The starting low byte was 255 to exercise page carry. With inputs
1–3 and all 256 screen bytes, a nonzero lock or timer suppressed
every advance. A platform offset of −1 cancelled every step of
one. Changing the threshold operand at $AFA6 to 81 and the store
operand at $B36A to 254 in a temporary copy caused the respective
Lean checks to fail.

```sh
nice ionice -c 3 uv run --no-project tools/check_warp.py \
  "$core" "$rom" "$happy" "$maru"
nice ionice -c 3 uv run tools/check_pipe_scroll.py "$rom"
nice ionice -c 3 uv run --no-project tools/pipe_carry.py \
  "$core" "$rom" "$happy" 7170 > "$out/carry-original.txt"
nice ionice -c 3 uv run --no-project tools/pipe_carry.py \
  "$core" "$rom" "$out/roof-delay.fm2" 7171 > "$out/carry-delay.txt"
nice ionice -c 3 uv run --no-project tools/pipe_carry.py \
  "$core" "$rom" "$maru" 7167 > "$out/carry-maru.txt"
```

### Lower landings

At base Y = 144, 160 or 176, start with the
ordinary landing trace. [LowerJump.lean](../Speedrun/LowerJump.lean)
proves by induction that the player is either grounded at the base
or airborne one to five pixels above it with a nonnegative vertical
speed byte. The history can contain arbitrarily many fresh jumps,
waits and landings. The check uses the following observations.

* On a jump the linked dry jump gate and vertical adder place the
  player four or five pixels above the base. The small-player head
  probe lies in column 30 at X = 472–487. For both a fresh $52 and
  used $23, [LowerHead.lean](../Speedrun/LowerHead.lean) checks the
  branches to $DCF6 or the block handler and the return from $BDA2
  with either block slot. A bump still requires the link through
  the intervening block code. The check leaves the timer free.
* On subsequent airborne updates the projected vertical adder
  permits a move of at most five pixels. Assume the speed plus
  fractional Y stays below 1,536 subpixels and nonnegative speed
  remains nonnegative until the foot check. A crossing then lies
  in offsets 0–4. Supply the ordinary landing trace there. Elsewhere
  carry height, airborne state and the head output to the next move.
* Only the fast pair needs the horizontal foot traces when the
  within-row offset is at least five. Supply the earlier tile and
  instruction evidence. The induction supplies the foot band and
  speed sign. If the first move lands, the next airborne move is
  a jump back into the foot band. Otherwise the first move itself
  goes through that band. Either way a required positive speed byte
  is cleared. The first landing can itself start the history.

**Top landing.** [TopRelaunch.lean](../Speedrun/TopRelaunch.lean)
applies the last-crossing argument up to the update before landing
at Y = 128. It permits waiting on top and then taking an ordinary
jump. The original interruption trace leaves at most thirteen
jump updates. A landing on the first drift move allows fourteen.
The kernel checks all three jump classes, holds 1–32 and ages 0–14. After takeoff,
whenever Y is at least 112 the player is still rising. Y can be at
least 120 only through jump update two.

The last forward push has to leave X in pixels 474–483 by the
schedule. The wall handler adds exactly one pixel, so the probe
starts in 473–482. [TopClear.lean](../Speedrun/TopClear.lean)
checks the NTSC code for these ten columns using the small-player
index and the specified tiles.

* For Y = 72–119, all 480 positions return with unchanged packed X
  provided the vertical speed is negative at Y = 112–119. For those
  80 positions the head check preserves the speed byte. The proof
  follows both feet and both iterations of the side loop. It uses
  agreement of the projected return with the observed exit and a
  separate trace preserving X up to the wall handler. These two
  observations would contradict a forward correction.
* This leaves Y = 128 after landing or Y = 120–124 while rising.
  At X = 473–477 the side selector is 1 after landing. For the
  25 rising positions the kernel follows the head, feet and side
  probes to the same selector. A forward correction needs selector
  2, so the final X would have to be at least 479.

But X stays below 477. The falling band establishes this before
landing. Any attempt to cross during landing, waiting or the jump
has a raw probe at X = 476 or 477. The player is still within
side height, so the right wall takes back a pixel unless speed is
negative, in which case there was no advance. `TopStep.ofMotion`
derives the pre-correction bounds from a projected land movement
call with bounded entry speed at most 3,895 in packed units.

This contradiction needs no move-two contact or detailed recovery
calls beyond the abstract recovery bound in the schedule. It still
requires the specified impact, falling band, landing and jump
model, map and slot conditions, and links between the projected
code and the observed movement and final push. Coverage of all
releases remains open, including paths outside the checked columns
that later return.

### Cartridge checks for interrupted jumps

Use the same patched QuickNES core and Maru movie as above.

```sh
nice ionice -c 3 uv run --no-project tools/check_lower_jumps.py "$core" "$rom" "$maru" > /tmp/lower.txt
nice ionice -c 3 uv run tools/check_top_jump.py "$core" "$rom" "$maru" > /tmp/top.txt
```

The lower check restores the frame 6783 map and prescribes a grounded
state. It pulses A when grounded, holds B and varies the horizontal
input across four patterns, including simultaneous Left and Right.
Each of 504 trials runs 24 updates. The height check ends when the
head probe leaves pixels 472–487. Three runs gave identical rows.
The final run also checked the full height, state and vertical sign
invariant for each in-column update under a brick. All 1,896 fresh
and 1,917 used updates passed. The updates share starting states
and are not independent trials.

| Initial overhead tile | Stayed inside for 24 updates | Left column first | Escaped height range first |
| --- | ---: | ---: | ---: |
| Fresh | 27 | 141 | 0 |
| Used | 21 | 147 | 0 |
| Empty control | 0 | 6 | 162 |

The independent top check calls $DC64 in py65 at pixels 473–483,
Y = 72–128, horizontal speed zero, both movement directions and
vertical speed bytes 0 and 255. In the 2,046 cases outside the
tested support conditions there was no correction. The other 462
gave 239 forward and 223 backward corrections. At Y = 128 with
either speed and at Y = 120–124 with speed byte 255, all 70 cases
at X = 473–477 moved left and all 70 at X = 478–482 moved right.
These artificial states test local behaviour and do not establish
reachability.


### Five airborne moves

[Skid.flightFive](../Speedrun/SkidFlight.lean) applies when the
camera requires more than twelve pixels of travel in fifteen moves,
or when the loss at release exceeds 14,176. Either condition makes
a recovery limited to 3,072 travel and costing at least 7,440
incompatible with the camera or the 21,616 deadline. With the
exact opening, a four-pixel shortfall implies at least one of
these conditions. The proof uses seven movement calls, nonnegative
initial velocity and the 21-move trace. No replay positions or
wall geometry enter this argument.

Suppose the sixth packed velocity is at most 2,415, or at most
2,643 while facing right. In both cases move seven is capped at
2,871. In the second case the extra byte of travel on move six
is offset by move nine. Turning away resets speed and keeping
Right limits the next gain to 228. In either case `sixthPrice`
proves at most 3,072 travel and at least 7,520 loss. Consequently
the sixth velocity must exceed 2,643 or exceed 2,415 while
facing away. Working backwards, a turn from Right at these low
speeds would reset speed, and a ground call ending away from
Right cannot increase it enough. The first five calls must all
be airborne, facing away from Right.

| Recovery move | Minimum packed speed | Maximum packed speed |
|---:|---:|---:|
| 1 | 512 | 711 |
| 2 | 752 | 1,127 |
| 3 | 1,168 | 1,543 |
| 4 | 1,584 | 1,959 |
| 5 | 2,000 | 2,375 |

[FlightFive.path](../Speedrun/FlightSpeed.lean) gives the exact
update at each of these calls. Facing stays constant. Each speed
increase requires filtered Right. The first call can add 304,
416 or 456 to an incoming force of at least 56. Moves two through
five can only add 304 or 416. At least one must add 416 since
711 + 4 × 304 = 1,927. A first speed of at most 671 requires two
or more such gains since 671 + 416 + 3 × 304 = 1,999. Positions
advance by 16 times the new speed byte with 24-bit wrap.
`openingRooms` now accepts a collision certificate on **any one**
of these five moves under the stated timing conditions.

[Witness.groundSixth](../Speedrun/FlightWitness.lean) rules out
extending this argument to six calls under the same assumptions.
It uses the exact opening, impact on tick 201, release at 213,
four pixels of shortfall and the 21-move recovery trace. Eight
local movement calls admit facing 3, five air moves, a ground
Right+B move reaching 2,831, then ground Left+Right at speed
byte 11. The prefix after tick 50 has only displacement constraints.
The first table can be stale and the running flag can be restored
between calls. This says nothing about the reachability of that
state sequence from power-on.

### Seven airborne moves with a continuous running flag

[Linked.step](../Speedrun/HeatCPU.lean) connects the table selected
at $B51C to horizontal movement. Ground movement first runs the
animation routine at $B58F. Air movement carries the speed and
running byte straight through to friction. The ROM proof checks
that horizontal movement preserves $0703. For a positive speed
byte below 25, a cleared running flag stays clear. Turning from
any other facing to Right clears it. With a clear flag, a move
ending away from Right gains at most 304, or 152 from Right.

This adds assumptions about the trace. The selector and animation
must see consistent fields, including the saved magnitude. The
movement call must see the selected table and the corresponding
input, velocity and running flag. Between its return and the
next selector the zero versus nonzero status of $0703 must persist.
The proof does not yet cover all intervening code.

[flightSeven](../Speedrun/FlightHeat.lean) needs these links on
moves six through fourteen. If the flag is clear after move seven
and the speed facing away is at most 3,095, the next seven moves
cannot make up the loss. The proof also allows higher speeds
facing Right. The limits are 3,056 travel in fifteen moves and
7,648 loss in 21. Coasting on move seven at speed at most 2,791
also fails, by [seventhCoast](../Speedrun/FlightCoast.lean).
Together these force two more airborne moves ending away from
Right, with the flag set before each. The grounded witness above
clears the flag and cannot satisfy these links.

[hotFlight](../Speedrun/HotFlight.lean) extends the links back to
move two. Once clear, the flag could never be set again in time.
The speed bounds force an increase on each move. With the flag
set and facing away, the only possible gain is **416 on every
move from two to seven**. This leaves the first selector free to
use a stale magnitude.

The route certificate also accepts a collision on any of moves
three through eight, or on either earlier move under the urgent
timing condition. [firstEight](../Speedrun/RecoveryPairs.lean)
limits total travel to four pixels through each of these moves.
For impact pixels 466–468, the position stays inside the proved
collision range of 474–487 at the chosen move.

### The tick 199 impact and tick 213 release

For the middle row of the four-pixel shortfall table, release
position is at most 121,872. The loss at release is at least
14,448, leaving at most 7,168 for recovery. This makes the
five-move proof applicable without any running flag assumptions.

[narrowRelease](../Speedrun/ReleasePrice.lean) assumes only the
recovery trace, the contender conditions, this position bound
and facing away on move three. If the first packed speed is at
most 695, facing away on move three loses one speed byte. On
move eleven, facing away costs another byte, while facing Right
limits the next gain to 228 and costs a byte on move thirteen.
Either way recovery costs at least 7,184, missing by 16.
Consequently the first speed is at least **696** and the
incoming force is at least **240**.

With the airborne selector and its table carried into movement,
`AirSelection.high` forces $0700 to be at least 25. A smaller
saved magnitude would give at most 255 + 416 = 671 even with
the running flag set. The speed byte itself is zero at release.
This restriction uses the early calls only. Two later calls
suffice to exclude this entire row as shown below.

[staleRun](../Speedrun/StaleRelease.lean) traces the saved magnitude
back through any consecutive stretch of horizontal movement calls
ending with absolute speed byte below 25 **before** subsequent
collision correction. Assume the value of $0700 carries from each
return to the next entry and finally to the release selector.
Every such call must be airborne with a zero direction command
at $0C. Even a nonzero command completely masked by collision
runs friction and refreshes $0700. A high speed followed by a
collision that zeroes the speed byte can still start this chain.

[driftForce](../Speedrun/DriftForce.lean) discharges the low speed
condition for up to thirteen updates from a zero speed byte. Even
at 456 per update the packed velocity stays between −5,928 and
6,183. Each call may use any dry-land table, a ground skid reset
and either wall correction. The model links speed, force and saved
magnitude across intervening code. Under these assumptions all
thirteen calls must preserve the impact force for the 199→213 case.

### The walking cap eliminates the middle row

[walkPrice](../Speedrun/WalkCap.lean) adds movement evidence for
calls 15 and 16 to the relaxed trace. They use the ordinary
selector at positive speed, including a current saved magnitude.
The incoming speed on move 15 is at most 6,159. The walking table
caps acceleration at packed speed 6,399. Breaking that cap needs
a grounded move ending facing Right, limiting the next gain to 228.
Even allowing 456 after a slower move, speed on move 16 is at most
6,855. Granting 456 thereafter still costs at least 7,216 in total.
That exceeds the 199→213 budget by **48 subpixels**. The route
certificate accepts this deadline independently of the force proof.

With call 17 also covered, `scheduleCrossing` requires at least one
grounded call on moves 15–17 starting between 5,944 and 6,399 and
ending facing Right at 6,400 or above. Otherwise recovery costs
7,536 and even the smallest release loss in the table, 14,081,
misses by one. This applies to all three four-pixel-shortfall rows.

[turnBack](../Speedrun/TurnBack.lean) uses calls 15–21. If every
speed at least 6,400 on moves 15–20 has facing Right, recovery
costs at least 7,424. That excludes any release loss above 14,192,
including the remaining tick-213 row. Thus it needs a second
grounded turn on moves 16–20, starting facing Right and ending
away while keeping speed at least 6,400 on both sides.

### Isolated horizontal calls meeting the 21-move tick-213 bounds

Run the local NTSC routines with the following command.

```sh
nice ionice -c 3 uv run tools/check_drift_force.py ROM
```

For impact 199, cross every force with four ground schedules
(all air or a single ground call on move 15, 16 or 17) and either
neutral drift or a masked Right on the last drift call. Of 2,048
sequences, 1,336 crossed speed byte 25 and none met the deadline.

For impact 200, start at X = 119,664 and speed byte 40. Prescribe
the right wall at impact, four idle calls and eight pushes.
Release at X = 122,096. Use airborne Right for fourteen moves,
ground Right+B on move 15, ground Left on move 16, and airborne
Right thereafter. At force 255 the two ground calls end at speeds
6,575 and 6,423. Test facing 2 with direction 1 throughout, and
facing 3 with direction 2 supplied at release and 1 otherwise.
In each sweep exactly forces 248–255 reached 21 whole pixels
and loss 21,600, leaving 16 subpixels. This is a counterexample
to excluding the last row using these horizontal calls alone.

The script supplies the initial RAM, movement directions, collision
masks, wall choices and movement routines. It does not simulate the
vertical path, camera, input filtering or intervening game logic.
Whether these calls can occur in one playable run remains open.
Their continuation misses the deadline as shown below.

### Eliminating all three four-pixel schedules

[tailPrice](../Speedrun/RecoveryTail.lean) extends the recovery trace
from 21 to 24 updates and needs movement calls only on moves 15–19.
When turning away from Right at high speed, the walk table either
limits speed to 6,399 or costs at least 152. Move 16 therefore ends
at most at 6,423 facing away, or 6,855 facing Right. In the latter
case moves 17–19 are capped at 7,083, 7,311 and 7,615, including
the possibility of another turn. Grant 456 per update thereafter.
Together with the 3,280 travel bound through move 15, recovery
costs at least **7,520**, or 7,552 if facing Right on move 16.

The eight force values meeting the old deadline in each of the two
direction configurations all cost exactly 7,520 through move 24.
For force 255, the next three speeds after move 21 are 9,159,
9,615 and 10,071. The final three moves lose 80, 48 and 16
subpixels respectively. Total loss at tick 237 is 21,744.

[pipeBrake](../Speedrun/PipeBrake.lean) keeps the six-move stop
window and checks motion on its final five moves. Losing less
than 1,952 would require reaching speed byte 23 on move two.
Dropping from at least 5,888 to at most 4,095 requires 1,793
units in four updates. Even three drops of 456 and one of 416
sum to only 1,784. A larger drop on move three needs a ground
turn to Right, cutting the next maximum to 228. The proof also
allows cancelled movement with a speed reset, which loses too
much distance to meet this braking budget.

[excludeFour](../Speedrun/DriftDeadline.lean) combines the bounds.
Release by tick 216 leaves space for all 24 updates before braking,
since the pipe is at least 1,348 pixels from the level origin.
At 576 ticks the budget is 23,552, leaving 14,080 at release.
Even the cheapest table row needs 14,081. Without the extra brake
evidence the deadline is 14,096, enough to exclude both tick-213
rows. The global route certificate accepts either direct braking
loss or the five calls. A candidate with impact pixels 466–468
must now lose **less than four pixels** during drift under these
assumptions. Other impact positions and smaller losses still need
coverage. The proof requires no extra pushes during the extended
recovery, and ordinary table selection at positive speed.

The QuickNES sweep retains the original first 21 updates and adds
three more, extending each random input stream with the same RNG.
All 515 eligible traces passed with minimum recovery loss 7,760.
All 29 successful main-room pipe entries passed. The ten HappyLee
variants lost 1,968 each and the Maru variants lost 2,192 (16)
or 2,208 (three). The `tail` and `pipe-brake` rows retain each
observation. These are related variations of two replay prefixes.

The following independent CPU check varies all 256 force bytes
and three choices on the last ground call. With a prescribed
collision mask that blocks Right, forces 160–167 achieve the
1,952 bound. Unmasked Right and neutral never achieve it. In
these eight cases the last move turns to Right and leaves speed
4,088–4,095, as required by `brakeTurn`. The test omits pipe
geometry and does not establish simultaneous Down input.

```sh
nice ionice -c 3 uv run tools/check_pipe_brake.py ROM
```

### Four-pixel losses elsewhere in the room

[wallSchedule](../Speedrun/WallSchedule.lean) removes the first-wall
position assumption. It uses the exact opening, a 24-move recovery
trace, ordinary motion calls on moves 15–19 and the stronger brake
evidence. There must be 24 updates between release and the start
of braking. This follows for a potential earlier split if release
occurs by tick 525 or at X ≤ 1,273. The global route certificate
passes these deductions to the coverage proof.

Drift lasts at most 14 updates and loses at most 1,040 subpixels
relative to a pixel per update. Losing at least 1,024 requires
exactly twelve updates. For eleven or fewer the gain is at most
1,792, short of the camera requirement. For thirteen or more the
release loss is at least 8,176 + 256 + 13 × 384 + 1,024 = 14,448,
above the 14,080 deadline.

The impact position must then lie between 640a − 7,808 and
640a − 7,792 in subpixels. Odd a would leave a fractional part
of at most 16. Even 2,048 drift and 3,280 recovery would then
fall short of the required 21 whole pixels. Hence **a is even**,
the impact pixel is **5(a/2) − 31**, and its fractional part is
128–144. The pixel must be one less than a multiple of five.

[fastForce](../Speedrun/FastTail.lean) uses the resulting recovery
budget of 7,536. Facing Right on move 16 costs at least 7,552.
Ending move 16 below speed byte 25 also costs too much, since
move 18 then reaches at most 7,083. The ground turn away from
Right therefore needs speed at least 6,552 after move 15. Working
backwards forces facing away on moves 1–14. A first packed speed
below 704 loses a speed byte on both moves three and eleven, when
only one is affordable. Thus the force at release is **248–255**.
Moves 15 and 16 must both be grounded, turning to Right and then
away again.

With the airborne release selector and twelve linked drift calls,
the force must already be present immediately after impact. All
twelve calls are airborne with zero raw direction. With the
additional position projections in
[coastColumns](../Speedrun/CoastColumns.lean), horizontal movement
then preserves the position and each wall correction is a whole
pixel. The interval 2,032–2,048 collapses to exactly 2,048. Each
of the eight pixels from the impact pixel through seven pixels
beyond it must admit a rightward push. This argument permits
backtracking and idle calls. Pixel j, counted from zero, must
admit that push by drift move j + 5. Any later and the remaining
moves cannot reach the endpoint.

The `phase-result` rows of `tools/check_drift_force.py` prescribe
impact at pixel 469 with a = 200. Cross fractions 112, 128, 144
and 160 with all 256 force values. Sixteen of those 1,024 cases
pass the opening, camera and 24-move numerical checks. They use
fractions 128 or 144 and forces 248–255. The two fractions give
losses 21,600 and 21,584 respectively. The test supplies the
initial position, force, wall calls and landing times. It checks
the opening budget without constructing the approach.

### The first push at pixel 469

[excludeCoast469](../Speedrun/CoastSide.lean) excludes the
four-pixel schedule at 469 given linked drift, direction and
collision traces. Only visits to the initial position in the
first five drift moves need collision evidence. The proof has
two parts.

* The opening loss of at least 8,176 and the impact phase require
  at least 368 subpixels of travel on the impact move. Even
  allowing 256 from a correction leaves positive horizontal speed.
  The direction routine at $B141 sets $45 to Right. On each of
  the next five moves its zero speed byte preserves Right. This
  uses continuity of $45 between calls, including up to the foot
  transfer. It does not constrain facing at $33.
* At $DD3D the foot branch copies $45 to the wall selector.
  For a side collision start at $DD5E with small-player index 14,
  pixel 469 and Y in 72–183. Assume $061D through $066D at stride
  16 are empty. At Y ≥ 168 also require $067D empty. The kernel
  runs both left probes for every such Y, leaving all other tiles
  arbitrary. Both miss. On re-entry to $DD66 the selector is 1.
  [SideRoute](../Speedrun/SideRoute.lean) checks the writes of the
  second iteration and its helpers. At $DD97 the decrement to zero
  forces a return. A wall call must therefore still have selector
  1. With speed byte zero this pushes left.

The contact model admits unchanged position or one wall call via
these foot or side paths. The proof still requires that the paths,
height at side-loop entry (after any landing adjustment), map and
links between calls hold. It does not establish those conditions
from room entry. In particular, a path embedded in the ceiling
could leave the height interval.

Run the independent collision test with the NTSC QuickNES core,
World ROM and Maru movie used for the room replay.

```sh
nice ionice -c 3 uv run tools/check_coast_side.py CORE ROM MARU
```

The test takes frame 6783 of the main room and calls $DC64 in
py65. It crosses pixels 469–476, both movement directions, vertical
speed bytes 0 and 255 and all Y bytes on three maps. Each of the
24,576 rows records map, pixel, direction, vertical speed, input Y
and signed pixel change. With Right and the coin cleared, 0 of
1,792 cases at Y 72–183 pushed right. Adding a solid tile at $065D
produced 98 rightward pushes over the same cases. With the coin
intact, 0 of 1,536 cases at Y 72–167 pushed right. Changing direction
to Left at Y 126 with vertical speed zero produced a rightward push
on both unmodified and coin-cleared maps. These are isolated calls
with prescribed RAM. Their initial Y precedes foot processing.

### Bounding height through the approach

[excludeHeight200](../Speedrun/CoastHeight.lean) starts at tick 198.
For any four-pixel loss, `FourSlip.approach` fixes the integer
position at every tick i from 50 to a to floor(5i/2) − 32.
Over that entire interval only sixteen subpixels of lost travel
are affordable beyond the opening loss of 8,176. In particular,
a = 200 forces X in 118,528–118,544 subpixels at tick 198 and
the impact to end on pixel 469. On ticks 199–201 the approach
budget and at most one pixel of correction put the probes in
464–471. A return to the impact position within four drift moves
can stray at most two pixels, since each step moves at most one
pixel and each outbound step needs a return step. Thus all probes
up to and including the required first push fit in 464–471.

For those calls the proof maintains Y in 73–176. It needs the
following conditions at tick 198 and derives them at each step.

* At Y 73–77 the next vertical move is stationary or downward.
* At Y 176 the next move is stationary or upward.
* At Y 160 or greater the coin at $067D is already gone.

The proof uses the following ROM checks and trace assumptions.

1. [VerticalMove.bounds](../Speedrun/CoastGravity.lean) checks the
   adder at $BFD7 through the store to $CE. Assume a packed vertical
   speed of at least −1,280 and a sum of speed and current fractional
   Y below 1,536. Each move changes integer Y by at most five.
   [fastFlightCap](../Speedrun/CoastPhase.lean) proves both bounds
   for the uninterrupted fast-jump model with 1–32 held updates,
   at any time after launch. Speed alone can reach **1,288**.
   At hold lengths 3 and 21, the fractions at moves 20 and 33
   respectively (counting from zero) are 240 and 80, so the
   carry still permits only five pixels.
2. [CeilingContact](../Speedrun/CoastCeiling.lean) handles the
   small-player head probe at 73–77 for $060D equal to $52 or $23.
   On the fresh brick branch that calls $BCED, assume the small
   player reaches $BDA2 with saved tile $52 and slot 0 or 1. The
   code checks the reset, item test and returns. Assume the
   resulting nonnegative vertical speed survives until motion,
   with no new launch there.
3. [CoinStep.clear](../Speedrun/CoastCoin.lean) uses the empty
   $066D and coin $C2 at $067D. A first crossing of Y 160 from
   above can reach only 160–164. The left foot clears the coin
   through the indirect store at $DE20. Assume it stays cleared.
   This matters because at Y 177 a coin still there can trigger
   a head pickup and bypass both foot checks.
4. [FloorLanding.snap](../Speedrun/CoastFloor.lean) starts after
   head processing with nonnegative vertical speed, no spring and
   floor tiles $54 at $068D and $068E. At Y 176–180 both feet,
   tile classification and the height store give Y 176. Require
   this path on downward entries once the coin is gone. Assume
   no descent from support. Elsewhere grant either unchanged Y
   or a snap down to a multiple of 16 in the first five pixels
   of a row.

This proves the height and coin conditions used by the side check
under these hypotheses. Reaching the initial state from room entry,
the map bytes and continuity between instruction fragments remain
open. The theorem excludes this four-pixel schedule only.

The selector extractor now includes the four head thresholds at
$DF8B–$DF8E and the climbing rows at $B44A–$B44F. A missing byte
previously reduced to 256, which an eight-bit data read could
truncate to zero. An opaque fallback now stops kernel reduction
on missing values. A mutation of the fresh-brick threshold checks
that the bump path depends on the table.

```sh
nice ionice -c 3 uv run tools/check_coast_height.py CORE ROM MARU
```

The script emits 34,764 rows from isolated CPU checks. The 1,920
flight updates match both packed position and speed. At speed
1,288, changing the fraction from 247 to 248 gives five versus
six pixels. Another 25,610 rows cross two starting heights and
five fractions with every speed from −1,280 to 1,280. There are
3,072 approach cases, 320 pickup cases and 3,840 ceiling and
floor cases, including a removed ceiling tile and an intact coin.
These vary RAM independently of play after taking the map from
QuickNES. They do not prove reachability.

The controller-only check uses two main-room prefixes. At tick 154
it switches to Right+B, adding A from one of ticks 155–198 for
1, 4, 8, 12, 16, 20, 24, 28 or 32 ticks, stopping at tick 199.
Longer holds can coincide over this horizon. The script repeats
the first branch to check save-state restoration.

```sh
nice ionice -c 3 uv run --no-project tools/check_passage.py CORE ROM HAPPY MARU
```

The 396 HappyLee branches all reached X = 118,544 at tick 198.
All 396 Maru branches were behind at X = 118,208. Each prefix
gave 24 distinct integer heights from 133 to 176, with the coin
gone in all 279 cases at Y ≥ 160. The output gives movie, start,
hold, X, Y, packed vertical speed, coin tile, player state, engine,
next Y and the position and entry checks. The latter uses observed
integer motion as a partial check on the sign of the next move.
It cannot detect a subpixel change that leaves integer Y unchanged.
No branch failed this check. The shared prefixes limit coverage.

### Matching direction at selector entry

[Matched.slow](../Speedrun/MatchedRelease.lean) checks the land
selector at $B51C. When $33 and $45 agree, the adder is at most
228 regardless of the saved speed at $0700 and running flag at
$0703. Carry the four physics table bytes into air movement with
a zero horizontal speed byte. Even with force 255 and any filtered
direction, the packed result is at most 483. This rules out the
first escape without any head or foot geometry. With at least four
pixels of drift loss it suffices to rule out the entire recovery.

This argument needs matching directions at the selector and its
table at motion entry. A wall push alone cannot establish either
condition. At zero speed the direction update can retain a previous
value. Simultaneous Left and Right can also set facing to 3.

The following independent CPU check starts with 24,576 cases. It
pairs movement Left and Right with facing Left, crossing every
force byte, direction command and collision mask with saved
magnitudes 0, 24 and 25 and respective running flags 0, 1 and 0.

```sh
nice ionice -c 3 uv run tools/check_matched_release.py ROM
```

Each row records force, command, mask, saved magnitude, running
flag, movement direction, adder, packed result, final facing and
stack pointer. With saved magnitude 25 and force 255, unmasked
Right reached 483 when matched and 711 when mismatched. This
attains both local bounds. Whether these inputs and stale fields
can occur together on an eligible release remains open.

The additional 1,024 `cutoff` rows hold mismatched directions
and unmasked Right fixed. Across all 256 saved magnitudes with
running byte 0 or 1 and force 239 or 240, the result reached 696
exactly when the saved magnitude was at least 25 and force was
240. The 32 `stale` rows vary air versus ground, direction command
and mask, starting at force 240 and saved magnitude 25. Only the
four airborne cases with a zero command kept 25. The check reads
$0700 immediately after friction or its bypass, before position
integration. These are isolated calls with deliberately chosen RAM.

### A jump under the used block

[SkidJump](../Speedrun/SkidJump.lean) checks one geometry that
blocks this escape. At $DCC1 take the small-player head probe at
launch (Y = 172, vertical speed −4) or after the head hit
(Y = 172–175, vertical speed 0–2).
Set the used overhead block at $066E to $23, the two foot tiles
at $067E and $067F to $52, the tile at $067D to zero and the
spring flag to zero. The kernel checks positions 474–487 with
arbitrary horizontal speed and force. On launch, the head hit
changes vertical speed to +1. With nonnegative vertical speed
the CPU skips that change, even when the head probe reads the
lower row at Y = 174–175. With rightward movement direction,
all thirteen cases reach $DF4B via the foot collision and leave
packed horizontal velocity ≤ 255.

The theorem `column` derives this range for a potential escape
from an impact ending at X in [466, 469). The required lead puts
Mario at X ≥ 487 after fifteen moves. From any of the first nine
moves he can gain at most another 3,312 subpixels by then, which
gives the lower bound even with backward corrections.

For the upper bound, at most seventeen drift ticks and two pixels
of travel in the first five moves keep X below 488. If those five
moves satisfy the ground bounds, the sixth packed velocity is at
most 1,851 even on an airborne turn. Granting full acceleration
thereafter still costs at least 7,984 subpixels over 21 moves.
The impact costs at least 256 and each drift tick costs at least
384, so the budget of 14,224 permits at most fifteen drift ticks.
Travel through move nine is at most 912 subpixels, keeping the
later probes below 488 too.

`underCeiling` applies this argument inductively to the first
possible airborne escape. `AirContact.slow` works backwards
from a hypothetical positive speed byte on return.

1. [The wall handler](../Speedrun/ImpedeKeep.lean) clears the
   speed byte on either correction. A positive byte therefore
   requires unchanged position and packed velocity at $DF4B.
2. [The probe trace](../Speedrun/SkidProbe.lean) from $DCC1 to
   $DF4B preserves those values. Lean checks the store addresses
   on both outcomes of branches and in nested helper calls. This
   uses the ordinary path with matched returns, no block-object
   call at $BCED and no intervening external writes.
3. The direction update at $B141 writes Right for a positive
   speed byte, regardless of the old direction. From $B14C to
   $DCC1 [the scroll and sprite proof](../Speedrun/SkidScroll.lean)
   checks that direction is preserved and the speed byte is
   preserved or cleared. It checks 266 instruction starts, with
   the two-instruction screen-edge clamp at $B02A treated as one
   step. Any entry directly at $B02C would need an independent
   store check. The certificate rejects a nonzero clamp value
   and a position store redirected to the direction byte.
4. The final pixel thus determines the probe pixel, and the
   selected side is Right. The checked collision then rules out
   the positive speed byte.

The coverage premise supplies the CPU states at those boundaries,
the vertical and tile layout, a scroll trace, and both the
instruction execution and memory trace through the probe. The
scroll trace allows arbitrary branch outcomes and indexed
writes within their addressing modes. It assumes normal stack
behaviour and no external RAM changes. Deriving these traces
from a complete frame remains open.

### After a fresh block hit

The overhead tile can change during a jump. On HappyLee's approach,
QuickNES shows $066E changing from $52 to $23 on tick 213. The
vertical speed byte changes to zero at Y = 172. These are frame
boundaries, so the earlier used-block proof alone cannot justify
the state at the head check.

For the four-move argument, [FeetContact.slow](../Speedrun/SkidJump.lean)
allows the collision proof to start at $DCF6, after the head check.
It needs the saved small-player probe index 14, a non-negative
vertical speed byte, $52 in columns 30 and 31 and no spring.
The kernel checks the sign branch for all 616 pairs of X = 474–487
and Y in 117–127, 133–143, 149–159 or 165–175. Column 29 must be
empty only for X below 477. This is where the coin can interrupt the
lowest band. The head tile and incoming registers are free.
The foot probes select side 1 for rightward movement, so the wall
handler clears any positive horizontal speed byte.

[check_foot_bands.py](../tools/check_foot_bands.py) starts at $DCF6
on the QuickNES map from frame 6783, varying X, Y, direction,
horizontal and vertical speeds and coin presence. The 61,488
artificial states include 21,054 calls to $DF4B, 30,408 skips,
8,106 landing decisions and 1,920 coin paths. The sweep checks
the foot decision independently of how the player got there.

[HeadTrace.keep](../Speedrun/SkidProbe.lean) proves that processing
the head hit preserves $45 and $57, including the $BCED block-object
call. It uses the store ranges in [BlockWrites](../Speedrun/BlockWrites.lean)
and the checked item dispatch destinations. The horizontal argument
then uses the same scroll and direction proofs as before.

For a fresh bump, `BumpTrace.stopped` proves that at least one
speed byte is zero at $DCF6. In a putative escape the horizontal
byte is positive, so this suffices for the foot check. The proof
accepts two kinds of evidence at $BDA2.

* [BumpEntry.slot](../Speedrun/IndexPipe.lean) derives X = 0 or 1.
  The page clear at $9071 establishes the slot byte at $03EE.
  `SlotHistory` carries its bound through any number of completed
  background calls. The current call runs up to the JSR to $BCED.
  [Prefix.fits](../Speedrun/IndexProof.lean) follows execution into
  nested calls and checks completed subcalls, including the optional
  coin collection. It bounds X at $BDA2 even with arbitrary X at
  $BCED. This assumes the slot byte survives untraced intervals,
  the [indexed store bounds](dash.md) and matched returns.
* Alternatively, track both speed bytes across the bump. For any
  X, the instructions at $BDA2–$BDB0 clear $9F unless the final
  STA $A8,X wraps onto $9F. That requires X = 247. In this case
  STA $60,X has already wrapped onto $57 and cleared horizontal
  speed. This argument covers the local stores for arbitrary X.
  The enclosing head trace still requires its own store bounds.

The checked stores from $BDB1 and $BD7B protect both bytes across
item dispatch and the two returns. The jump at $DCE7 takes the
result to $DCF6. This still requires the bump path and matching
execution traces. It does not establish which jumps hit a block
or which vertical positions can occur there.

With the coarse opening, the first three moves can still reset
speed. Starting with move
four, `noReset` makes a correction incompatible with the budget.
Consequently `Ceiling` needs to cover air calls on moves one
through three and only the first air call in moves four to nine.
The proof allows any of the thirteen vertical states independently
on each such call. Their reachability is a separate question.

`ceilingSplit` gives the 1,891-frame lower bound if every relevant
single contact has the stated impact range, a matching movement
sequence and this geometry for its early air calls. Proving that
coverage remains open. Earlier jumps, different tile states,
other walls and overlapping contacts need further work.

Run the cartridge proof and independent CPU checks with

```sh
nice ionice -c 3 lake build
nice ionice -c 3 uv run --no-project tools/prove_accel.py --skid "$rom"
nice ionice -c 3 uv run --no-project tools/check_impede.py "$rom"
```

For each of the fourteen positions and thirteen vertical states,
py65 checks speed bytes −40 through +40 with a varying force byte.
All 14,742 used-block trials reach the correction routine. Removing
only the overhead block lets the 1,134 launch cases reach the side
probes, while all 13,608 nonnegative vertical speed cases still
reach the correction. Removing the floor too sends all 14,742
cases to the side probes. The controls stop at those probes and
make no claim about the next collision.

Starting directly at $DCF6, py65 checks horizontal speed bytes
1 and 40 at every pixel pair with vertical bytes 0–127. All 39,424
cases reset horizontal speed. The 616 controls with vertical speed
−1 or −128 reach the side probes. Starting at $DCC1 with a fresh
$52 block, both slots at all fourteen X pixels clear vertical
speed before the feet and reset horizontal speed on return.

Of all 256 index bytes tested at $BDA2, only 247 defeats the
vertical reset. Index 175 redirects the final store to $57 but
still clears $9F. Lean checks both cases against the ROM.

The fresh-block controls use both slots, all fourteen X pixels
and both states of the coin above. In addition to 56 unmodified
cases, py65 redirects each slot load separately to $03EF, seeded
with 247. Without the coin the first load determines the index.
With the coin the reload at $BE3A takes precedence. All 56
effective mutations reached the side probes with $9F = $FE and
$57 = 0. All 56 ineffective mutations and 56 ordinary cases took
the wall correction. Lean rejects both modified slot loads.
These tests use modified code only in the test CPU's memory.

A separate py65 check starts at $B141 and runs through the return
from $DC64, including scrolling, sprite bounds and the probe entry.
It uses camera lead 112, timer 12, small Mario, both old directions
and the same position, speed and vertical ranges. All 29,484 cases
reach the expected probe and wall handler and return with speed
byte zero and unchanged force. As a control, redirecting the
direction store to $46 leaves a stale Left in $45. At X = 481 the
positive speed byte 10 then survives. This control uses modified
code only in the test CPU's memory.

The unmodified X = 481 case with initial direction Left and
speed byte 10 also supplies the branch choices for `scrollWitness`.
The 278 program-counter values start at $B14C and end at $DCC1
inside the call to $DC64. A model requiring every call to return
before the trace ends would exclude that prefix. Lean checks the
route against the cartridge and constructs an abstract trace
with stores writing back their old values. This checks that the
control flow is admitted. Actual store values remain unrestricted
in the preservation theorem except at the checked speed clamp.

### Alternative slowdown tests

The following patterns can also be used without tracking the camera.

* In 19 ticks gain at most 17 pixels. Then spend 21 ticks recovering
  from speed at most 255 with at most 456 additional units per tick.
* Twice gain at most 2.5 pixels over two ticks and pay the same
  recovery envelope each time.

The opening costs 17,632 subpixels, either pattern costs at least
14,496 and braking costs 1,936. At 576 ticks even the upper bound
on final position falls 272 subpixels short. HappyLee satisfies the
first pattern starting on tick 200. Maru satisfies the second from
ticks 200 and 368.

## Warp room

[Roof.lean](../Speedrun/Roof.lean) reuses the first 32 steps of
`Dash` starting at X = 24. After that, grant full speed up to the
last ten ticks before reaching the gap at X = 957. Count backwards
from the speed at that crossing. Allow a walking clamp, a skid reset
below speed byte 11 and braking by 416 packed units per tick.

Assume X is still at least 957 eleven ticks after the crossing.
Over the twelve movements ending there, allow one net pixel of
rightward push beyond the velocity integral. Maru uses that pixel.
Backwards summation proves the velocity then cannot be below −2600.
At −2600 or below, even maximal preceding speeds would give at most
−336 subpixels over the twelve ticks before the push. The starting
point is left of X = 957.

For the first 28 updates after the crossing assume speeds decrease
by at most 416 per tick and stay at or above −6144. For the next
nine grant 456 per tick, then grant full speed all the way back.
The pipe needs X below 813. These are horizontal consequences assumed
for a particular fall and landing. The proof does not derive the
fall duration from vertical physics.

| Packed speed at crossing | Earliest crossing | Minimum return |
| --- | ---: | ---: |
| ≤ 2815 | 396 | 79 |
| 2816–3600 | 395 | 80 |
| 3601–4000 | 394 | 81 |
| 4001–4800 | 393 | 82 |
| 4801–5300 | 392 | 84 |
| ≥ 5301 | 390 | 85 |

The first row uses the clearance lemma. Faster entries use the speed
at the crossing directly. [RoofWitness](../Speedrun/RoofWitness.lean)
attains 475 ticks with crossing speed 2976. `FourTwo.tight` pairs
it with a synthetic 577-tick main room. Controller feasibility
remains open for that main room.

## Replaying the 475-tick warp room

[The input edits](../tools/roof_splice.py) use HappyLee's published
NTSC FM2. Count updates from the first playable state of the roof.
Add Right on ticks 292–295 and 306–321. While Mario is moving at
the speed cap, these inputs change his fractional velocity without
changing the distance travelled. At tick 386, packed speed rises
from 10,352 to 10,448. Pressing both directions on the next update
clamps speed to the walking range but retains the new low byte.

Mario now reaches exactly X = 957 on tick 395. Hold Left on ticks
396–420 and release on 421–423. The landing is at X = 240,064
subpixels with packed speed −6,144. Resume the original inputs
from tick 425 one tick early. The turn after landing is still
needed in this replay. Entry on tick 475 is 80 subpixels inside
the upper limit of 813 pixels.

| QuickNES variant | Main | Roof | Warp entry frame | 8-1 control | $09 at control | Axe |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original | 588 | 476 | 7,721 | 7,931 | 160 | 17,865 |
| Earlier entry, original 8-1 | 588 | 475 | 7,720 | 7,931 | 161 | Miss |
| Delay in main room | 589 | 475 | 7,721 | 7,931 | 160 | 17,865 |
| Earlier entry, revised 8-1 | 588 | 475 | 7,720 | 7,931 | 161 | 17,865 |

The direct edit inserts one neutral input after the earlier warp
entry to keep subsequent controls on the original frames. The
frame rule preserves the start of 8-1, but the internal counter
differs. The first vertical divergence in 8-1 occurs on frame
8,025. Changing the 8-1 inputs works, as does delaying the first
pipe by one frame. The shorter combined route still needs another
12 ticks to catch the preceding bus.

Run with the stock QuickNES core, World ROM and source FM2. Choose
an empty output directory such as `replays/` (ignored by Git). Omitting `--output-dir` skips saving
the movies. The script reads both generated FM2s back and replays
them from power-on. It checks the two controls as well. The Lean
checker compares all 476 positions, opening samples and every
velocity used by `Roof.witness`. Lean proves optimality in
`Roof.Path`. The mapping from emulator RAM to that projection is
tested separately.

```sh
nice ionice -c 3 uv run --no-project tools/roof_splice.py \
  "$core" "$rom" "$happy" "$out/roof.trace" --output-dir "$out" \
  --main-trace "$out/main.trace"
nice ionice -c 3 lake env lean --run tools/roof_splice.lean "$out/roof.trace"
nice ionice -c 3 lake env lean --run tools/main_splice.lean "$out/main.trace"
```

[MainWitness](../Speedrun/MainWitness.lean) checks the 588-update
main room of the revised 8-1 run. The comparison uses all 589
positions from frames 6582–7170. It checks speed, facing, direction,
running state, timer and pad in the opening and recovery windows,
plus drift speed, facing and the frozen camera origin of 357.
The impact ends at update 201. Eighteen drift moves include two
retreats, at 208 and 212. Recovery starts from the state at 219.
Lean checks the displacement inequalities during drift and uses
the horizontal frame model for the first 50 and the 40 recovery
moves. The witness does not reconstruct the block contacts from
controller inputs.

The original and both successful edits matched all eight
[split boundaries](warps.md#which-splits-are-forced-on-a-tie)
in stock QuickNES. The unrepaired edit still misses the axe.
These replays share inputs and serve as consistency checks.

## QuickNES checks

To compare the opening frame model to the emulator, run

```sh
nice ionice -c 3 uv run --no-project tools/check_drop50.py \
  "$core" "$rom" "$happy" "$maru" > /tmp/drop50.txt
```

From each of the two frame-6,582 save states, check the original
movie, the opening witness and 128 seeded sequences. Seeds 0–63
vary A, B, Left and Right on every update. Seeds 64–127 add Up
and Down. The sequences are paired across movies and share their
respective prefixes. Restored originals must match direct replays.
Lean checks each transition against `Frame.next`, including X,
velocity, facing, movement direction, running flag and timer.
All 13,000 transitions matched. The witness reached 23,824 from
both starts. The original movies reached 23,824 and 23,488 for
HappyLee and Maru respectively. The log contains every input
and observed state. These comparisons test the model assumptions.

Use the [same NTSC files and core](../tools/README.md) as the other
route checks. The first command records the individual observations.

```sh
nice ionice -c 3 uv run --no-project tools/check_roof.py \
  "$core" "$rom" "$happy" "$maru" /tmp/roof-open.txt > /tmp/roof.txt
nice ionice -c 3 lake env lean --run tools/dash.lean --roof /tmp/roof-open.txt
nice ionice -c 3 lake build --quiet
```

Compare a restored unedited replay with power-on in each room.
For each movie and room use seeds 0–63 to replace one to four
controller inputs. In the main room split seeds 16/16/32 across
ticks 190–226, 360–390 and 565–587. Require a down pipe followed
75 ticks later by World 4 control at X = 24 by tick 700. In the
warp room edit ticks 371–427 and check World 8 pipe entries by
tick 530. Successful exits must satisfy every projected bound.
The samples share prefixes and do not measure a success probability.

| Movie | Main exits / trials | Warp exits / trials | Uncovered exits |
| --- | ---: | ---: | ---: |
| HappyLee | 10/65 | 20/65 | 0 |
| Maru | 19/65 | 10/65 | 0 |

In all 29 main exits the camera was at 1,216 with lead 132 and
the expected cursor, pointer, page and right edge. HappyLee's
original episode runs from 200 to 252 including recovery. Maru's
run uses 200–223 and 368–391, reaching leads of 122 and 132.
Two additional controls hold Right+B from tick 571. At tick 585
for HappyLee and 581 for Maru the camera reaches 1,217 and the
cursor goes from 15 to 18 as the destination changes to (66, 8).

The same command searches for the relaxed witness from both
first impacts. Hold any combination of A, B, Left and Right on
ticks 202–208, then any combination on 209–223. Each `seven` row
records both libretro masks, displacement in subpixels and the
collision timer at the end of each block, then the final lead.
None of the 256 pairs per movie reached 132 at tick 223. Leads
ranged from 94 to 114 for HappyLee and 97 to 122 for Maru. These
constant inputs leave arbitrary frame-by-frame changes and other
impact states unexplored.

The `release` rows test each of the 64 combinations of directions,
A and B on the next move for k = 8–17, with k = 1 and 18 as controls.
Both movie prefixes are fixed through tick 201 + k. Maru never
passes the travel and reset conditions together. HappyLee passes
at k = 13 and 14. Each set of 64 inputs then gives 32 rightward
pushes and 32 backward corrections, all with speed byte zero.
Neither position satisfies the delayed release bound. At k = 18
eight inputs avoid a fresh collision on HappyLee's path.

The `drift` rows retain k, both positions, shortfall and the old
and new tests before reading the next input. Neither prefix clears
the new test at any k. For HappyLee at k = 8, 9 and 10 the gains
are 1,264, 1,520 and 1,776. At k = 11 (tick 212) the backward
correction leaves a shortfall of 1,296.

### Cutting off a drift before the release is known

[Skid.prefix212](../Speedrun/SkidDrift.lean) takes the five
QuickNES positions at ticks 201 and 209–212. The first four
possible releases all miss the camera requirement. Any later
release requires **at least 400 subpixels on tick 212 → 213**.
Tick 212 has already lost 14,240 subpixels of the 14,480 allowed
through release. Since the room cap makes loss nondecreasing,
even the next tick can spend at most 240. This uses the same
main room as the candidate and needs no exact opening.

[DriftCall.cap](../Speedrun/DriftCap.lean) limits this move to
**256 subpixels**. The incoming packed velocity may be as high as
3,895. The largest land gain of 456 leaves at most 4,351, so the
signed speed byte is at most 16. Movement contributes at most
16 × 16 subpixels. A positive wall correction requires nonpositive
speed, so the two gains cannot add. The proof handles both wall
directions, wrapping, airborne and ground calls, a skipped movement
on a spring, and ordinary background paths including coin exits.

The proof assumes a bounded land velocity and physics table at
motion entry, the filtered input range, a starting coordinate of
at least 640, and agreement on coordinate and speed byte at the
background routine. It requires a valid initial block slot and
an execution of the modelled background path. The ROM checker
instantiates `driftBound` and `excludeHappy212` with the local
movement, background and wall certificates. It does not derive
the execution or those five positions from power-on.

The more general `Skid.cutoff` excludes every release for an impact
if no earlier position can meet the camera requirement and an
ordinary slow move starts with more than 14,096 lost. For example,
`Skid.wallBox` covers impact at tick 201 at pixel 468 or further
right, with X below 121,904 on ticks 209–211 and below 121,584 on
tick 212, given the same call conditions on the next move.
`Skid.openingRooms` supplies this loss restriction to the global
route certificate at every qualifying tick before release.

### Drift and recovery checks

The `drift-cap` rows record the trial, release tick, mask or seed,
move index, incoming velocity, displacement and new timer. They
use frame-boundary speed as a proxy for motion entry. All 1,024
release and 15,398 recovery moves in the range −10,240 to 3,895
gained at most one pixel, including 408 and 1,917 exactly at the
bound. Outside that range 464 of 512 release moves and 390 of
793 recovery moves exceeded one pixel. At HappyLee tick 212
the incoming packed velocity was 244. Across 64 masks the gains
were −256 (24), −32 (4), −16 (4), 240 (8) and 256 (24).
These are correlated checks, including trials with fresh pushes.

The `slots` rows record the initial $03EE and every change through
tick 700, including the overrun control and unsuccessful paths.
All 132 schedules started with slot zero and exercised both slots.
There were three to eight changes per HappyLee schedule and four
to eight per Maru schedule. No frame boundary showed another value.
These observations cannot exclude changes within a frame.

The `recovery` rows check 21 moves from HappyLee tick 219 and
Maru ticks 202 and 370. Seed −1 replays the movie. Seeds 0–127
randomise A, B, Left and Right independently on each move. After
all 128 HappyLee trials received a fresh push within five moves,
seeds 128–255 retained the first five moves and randomised the
remaining 16. All 128 follow-ups also encountered a forward push.
Both sets passed on both Maru releases. All three originals passed,
with 15-move gains of 1,984, 3,104 and 3,168 subpixels respectively.

The `first-speed` rows give the first packed velocity and facing,
15-move gain and 21-move loss for the 515 eligible sequences.
Of these, 143 satisfied the slow release condition, including
71 per Maru release. All passed the tighter bounds. The other
372 include both original Maru traces, whose gains exceed 3,072.

The `turn` rows check every change from facing right to another
direction with incoming packed speed 256–2,815, including sequences
with fresh pushes. The three releases yielded 119, 17 and 13 such
updates respectively. The largest outgoing packed speed was 208.
These checks exercise the local turn bound independently of whether
the release qualifies for the earlier bus.

The `selector` rows record facing, movement direction, incoming
packed velocity, the next adder, outgoing speed and facing, and
both player states. The `seven` input pair is encoded as 512 times
the first mask plus the second. On the 512 two-block variations,
2,476 moves started with a zero speed byte and matching directions.
The adders were 152 (160 moves), 208 (1,432) and 228 (884). The
largest outgoing speed was 480. Among 1,976 mismatches, 136 exceeded
483. None of the three fixed releases in the recovery sweep had
matching directions. In particular Maru had facing 2 and movement
direction 1 at both releases. These boundary observations test a
proxy for the selector entry and include ground calls.

The `flight` rows check every eligible trace against the five-move
predictions. They record release, seed, gain, loss, whether the
bounds are required and whether they hold, followed by seven
speeds, seven facings, seven player states and the five adders.
Both unedited Maru traces gained more than 3,072 and satisfied
the predictions with five successive 416 gains. The other 513
eligible traces crossed neither threshold. Of those, 134 still
satisfied the five-move predictions, illustrating that the
conditions are only necessary. State bytes at frame boundaries
can hide a landing and are recorded separately.

The `early-heat` and `heat` rows cover moves two through fourteen
for all 771 variations, including fresh pushes. Of 10,023 frame
transitions, 3,906 were outside speed bytes 1–24. The other 6,117
had matching saved magnitudes and movement direction Right.
All passed the flag and gain checks. The flag stayed set 5,096
times, stayed clear 833 times and cleared 188 times, including
all 179 turns to Right starting with the flag set. Four clear-flag
moves reached the 304 bound and one reached 152 from Right.

The `seventh` and `hot-flight` rows check the numerical consequences
on the same 515 eligible traces as `flight`. Both original Maru
recoveries had six consecutive gains of 416 and reached 3,016
and 3,092 respectively on move seven. Another 66 traces met
the numerical conditions without crossing either threshold.
These checks use frame boundaries as proxies for call entries.

The `fast-pattern` rows retain the speed and facing tests of
`FastAir` and report the player state on either side of the call.
A frame boundary can hide the air routine on landing. Across all
257 sequences per release, HappyLee had no matches. Each Maru
release gave 369 matching moves in 199 sequences, including 186,
156, 15 and 12 matches on moves one to four respectively. Both
sets use the same random inputs. The observed pixels were 466–467
and 852–853, outside the 474–487 collision proof. This checks that
the pattern occurs in play. Coverage inside the wall remains an
assumption.

The traces also passed for every episode in the 29 successful main
exits. The generated trials are correlated checks of the movement
premises. They do not estimate the probability of a faster run.

The [warp check](warp-gate.md) generates the local Lean proof.
For an independent CPU check run

```sh
nice ionice -c 3 uv run tools/check_enemy_records.py "$rom"
```

The 144 py65 cases cover all six slots at origins 1,213–1,220.
Changing the enemy page to 6 keeps the record out of range.
Changing only the world to World 3 reaches the transfer join
above 1,216 but leaves the old destination intact.

The remaining 101 main and 100 warp trials missed the respective
criteria. Lean checked both unedited openings, 64 updates in total.
On HappyLee's recorded positions, adding 16 subpixels at main tick
588 violates the braking check. Subtracting one subpixel at warp
tick 407 violates clearance. Both synthetic changes were rejected.

## The vine

[Vine.lean](../Speedrun/Vine.lean) measures from underground control
to entry into the World 8 pipe. We refund all 75 ticks of the
intermediate pipe and entrance already in the split record, so the
previous bus allows **1,126 ticks**. Both arguments use disjoint
intervals. They grant a pixel of initial vine height and any starting
phase. Growth can advance on phases 2 and 3 of each four-tick cycle.
The credit function `min(phase, 4 − phase)` gives a lower bound of
2h − 4 ticks to reach height h, including pauses.

* With a roof crossing, reaching the vine block from X = 40 takes
  at least 391 ticks even at full speed. Allow eight pixels for the
  head probe. The two vines need 60 and 188 ticks to reach heights
  32 and 96. Climbing from Y = 240 to 152 needs 100 ticks even
  granting a pixel of fraction. From X ≤ 80 to X ≥ 957 and back to
  X ≤ 812 costs 351 + 58 ticks. Even granting free underground ascent
  and room transfer, **1,148 ticks** imply at least **1,912 frames**
  from intro load to 8-1 control, one bus behind the reference.
* Even direct access to the pipe at X ≥ 804 costs 290 ticks after
  release. Here assume the ordinary opening fall for 50 ticks, so the
  approach costs 418. The first climb starts at 8 ≤ Y < 32 and ends
  at Y ≤ −29. The written row at (96 − h) div 16 must match the
  lower probe at (Y + 24) div 16. Starting higher saves climbing time
  but takes more growth. Together they cost at least 122 ticks. Add
  24 ticks for common loading tasks and the same 188 + 100 ticks upstairs.
  **1,142 ticks** exclude the earlier bus but allow a tie.

### Code and replay checks

After `lake build`, run the following with the [replay
inputs](../tools/README.md) and the World NTSC ROM.

```sh
nice ionice -c 3 uv run --no-project tools/check_vine.py CORE ROM HAPPY.fm2
```

The checker generates a temporary Lean file from four PRG slices.
It checks the growth update at `$B95B` for every frame-counter byte
including wraparound, the height gates at `$B999` and `$B0AC`, and the
vertical update at `$B3CF`. With speed bytes `$FF` and `$20` and no
underflow, the latter subtracts exactly 224 subpixels, including
carries across the fraction and both position bytes. This uses
the local instruction semantics in [Selector](../Speedrun/Selector.lean).
The proof assumes the call sites, frequency, speed setup, initial
heights, geometry, probe selection and transfer sequence. It does
not exclude corruption or an alternative entrance.

The controller test follows HappyLee through the block hit at tick
455, builds steps, grabs the vine and waits 0 through 15 ticks before
pressing Up. It reuses part of the roof input with a speed correction
at roof tick 153. With zero wait the selected row first contained
`$26` at tick 521. Automatic ascent began at tick 715 at Y = 31.
Spawn, full growth, top and release occurred at 811, 1,002, 1,102
and 1,127. Mario went from X = 75 to 958 and entered the pipe at
X = 812 on tick 1,593. Each wait shifted ascent and every subsequent
milestone by exactly that wait. All 16 schedules reached World 8.
These are variations of one route. They exercise both sets of
inequalities and give no evidence that direct access is feasible.
