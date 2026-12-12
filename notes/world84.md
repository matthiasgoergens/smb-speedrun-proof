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

The model assumes this sequence of rooms and at least 48 + 122
ticks for each down pipe and 52 + 122 for the side pipe. It allows
arbitrary extra time. The room witnesses are mathematical paths in
relaxed movement constraints. They need not have jointly realisable
inputs. QuickNES independently attains the reference timing.
Neither the emulator replay nor its connection to the model is
verified in Lean.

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
  at least 246 ticks. Four updates after this wall contact assume
  X below 2419, placing the X + 13 side probe left of the wall at
  2432. For the next 16 moves grant a walking-speed climb with
  initial fraction 255 and gains of 456 once then 416, counting
  two acceleration updates already spent. This gives 16.875 more
  pixels, short of the X = 2436 pipe threshold. The route can
  use any enemy interaction that preserves these inequalities.
* **Axe.** From X = 4152 the right foot at X + 12 needs to reach
  4816. Even granting an empty room, after 277 moves the bound is
  X = 4802.6875. The model does not optimise the last necessary
  controller input.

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
The revised model checks the wall edge four updates later.
All 198 trials entering the raised pipe within 30 ticks of the
original contact passed this edge check. Six late contacts on
tick 273 failed it and did not enter. This sweep detects pipe
entry only. The paired room tests above also check the destination.
