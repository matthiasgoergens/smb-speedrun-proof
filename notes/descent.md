# How many pushes can a slow fall earn?

In the ordinary NTSC pipe route, the top of the flagpole base is at
Y = 192. When Mario's feet are 32 pixels below his origin, an origin
in Y = 165–175 can trigger a sideways push instead of landing. The
[earlier bound](castle.md#falling-into-the-base) assumed the integer Y
advanced by four each time. The new proof allows slower approaches.

## From the jump to the floor

[Descent.lean](../Speedrun/Descent.lean) uses 1/256 pixel units.
It allows any upward acceleration schedule bounded by the jump table.
Even releasing A immediately puts Mario above the following heights
at the indicated checkpoints, from any launch at Y ≤ 176.

| Jump class | Checkpoint | Strict Y bound | Minimum gravity while falling |
| --- | ---: | ---: | ---: |
| Slow | 10 | 153 | 112 |
| Medium | 12 | 150 | 96 |
| Fast | 10 | 153 | 112 |

Before that checkpoint the velocity is negative. Afterwards consider
a velocity v below 864 and count backwards. With minimum gravity g
the preceding nine updates can contribute at most the sum of
max(0, v − ig) for i = 1 to 9. Earlier positive contributions are
impossible since 9 × 96 = 864. Lean proves this inductively, including
the case of a jump still rising at the checkpoint. Clipping at 1024
cannot make a positive speed fall below 864.

Thus reaching Y = 165 on descent takes speed at least 864. Three
further updates advance at least 864 + 960 + 1024 = 2848 subpixels,
more than the entire 2816-subpixel band. At most three deep checks
are possible. [JumpFlight.lean](../Speedrun/JumpFlight.lean) applies
this to the packed update with the two separate clipping comparisons.
The [reference witness](../Speedrun/ReturnWitness.lean) uses a tap
from Y = 48 with the first deep check on jump tick 50.

## Without a bound on the number of checks

[LongFall.lean](../Speedrun/LongFall.lean) separates the horizontal
argument from gravity. The contact assumptions are still needed.
Even arbitrarily many foot pushes cannot preserve a recorded speed
of 25 at a launch deep enough for a two-tick grab. Switching to a
left push requires a fresh low speed. Waiting on the floor cannot
restore the required combination of position and recorded speed.

Count ticks from the first engine-8 frame on return. Up to tick 232
the approach stays at or left of X = 3154.1875. Even with the maximum
advance, the one-pixel correction on tick 233 leaves X below 3156.
The proof discards all those early pushes. A landing by tick 236
has at most two effective pushes. With three, landing is still too
shallow for the 125-tick walk. Combining this with the room and
timer bounds leaves just one possible improvement.

| Event or cost | Necessary value |
| --- | ---: |
| Opening and bonus | 368 and 111 ticks |
| Deep checks | At least ticks 234–237 |
| Landing | Tick 238 at X ≥ 3158.75 |
| Jump | Tick 239, without waiting |
| Grab | Tick 241 |
| Castle walk | 125 ticks |

[VerticalRoute.lean](../Speedrun/VerticalRoute.lean) rules out this
sequence by propagating a vertical invariant from the return pipe.
The projection permits successive jumps, floor landings, resets
high on the stairs, and early arbitrary motion with enough time
for speed to recover by tick 234. The recovery test allows speed
down to 30 × (tick − 225) through tick 225. Thereafter it uses
96 × (tick − 225) through tick 234. An ordinary rising update must
add at least 30 to speed. A new jump can instead start a fresh
ascent bound. A landing on the pole base needs X ≥ 3156 and hence
tick 233 or later. It resets vertical speed too late to regain
Y = 165 by tick 234. [PoleTail.lean](../Speedrun/PoleTail.lean)
also works with just a suffix starting on tick 225 if already falling.

The proof uses a running cap of 640 subpixels for steps outside the
foot column. A separate bound discards a trajectory already too far
away to reach pre-snap X = 3158 by tick 241 at that cap. All these
cases still assume the ordinary dismount, castle walk and joint room
clock. There is no exhaustive ROM proof that all enemy impulses,
collisions, resets, input timings and flag interactions fit them.

## Reproduction

Use the [pinned QuickNES setup](../tools/README.md) and World ROM.

```sh
nice ionice lake build
nice ionice uv run --no-project tools/gravity_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 \
  /path/to/maru-rtarules.fm2 > /tmp/gravity.txt 2> /tmp/gravity.log
nice ionice lake env lean --run tools/gravity-check.lean /tmp/gravity.txt
nice ionice uv run --no-project tools/vertical_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 \
  /path/to/maru-rtarules.fm2 > /tmp/vertical.txt 2> /tmp/vertical.log
nice ionice lake env lean --run tools/vertical-check.lean /tmp/vertical.txt
```

These are deterministic comparisons with overlapping prefixes.
Fresh play calibrates the RAM restores. The first suite uses ten
opening states, holds of 1–35 ticks, releases and re-presses,
direction changes, seeded inputs and the two staircase jumps. It
compares 57,035 rows across 1,542 jumps including landing. The
staircase traces continue through the horizontal pushes. There were
343 first descending samples below speed 1024 in the band and 1,129
jumps with three checks. No jump had four. A slow tap entered at
speed 912 and a medium tap at 926. Fast jump run-28-hold-0-3 reached
1288 on tick 20 because the speed fraction was only 8. Replacing
that speed with 1024 made the checker reject the row.

The second suite reuses the 1,501 return schedules through tick 237
or engine change. An exploratory projection missed 4,317 updates,
mostly from gravity 40 when walking off the pipe before jumping.
Other misses included the reference enemy bounces. The recovery
argument covers those early changes. Seven observed base landings
needed the late base rule, including three at tick 233.

Of 185,717 rows, 1,501 are roots, 1,129 are engine changes, 183,073
satisfy the executable vertical projection and 14 meet the horizontal
cutoff. The checker tests X gains on engine-8 steps. Engine changes
are recorded separately and future steps beyond the sample horizon
remain assumptions. A mutation to speed 863 on HappyLee tick 234
failed on that tick and the next.
