# World 8-2 on the NTSC clock

[Bullet.optimal](../Speedrun/Bullet.lean) gives a minimum of
**1,977 frames** from first control to 8-3 load for the covered
finishes. With the next card it takes at least **2,143 frames**
to first control of 8-3. Both movies take exactly that long.
The [full-run proof](../Speedrun/Warps.lean) charges this cost
without prescribing the arrival state in 8-2.

The ordinary countdown and exit clock require grab plus door in
at most 1,477 ticks to catch the previous bus. Even with a standing
start as fast as [Dash](dash.md) allows, this leaves at most 96
ticks after the grab. The ordinary small castle takes at least
125. The bonus pipe is too slow even with a free door transition.
The previous [relaxation](../Speedrun/WholeRun.lean) instead granted
a grab on tick 1,476 followed by conversion just one tick later.

## Why the fast finish needs an enemy in this model

At the near side of the pole, the right foot is above the solid
base. Translate the [1-1 contact test](../Speedrun/PoleWindow.lean)
by 288 pixels. Immediate release needs pre-snap X at least 3446,
Y from 162 through 167 and upward velocity. A deep foot check on
the following frame can trigger the collision that starts conversion
in place of walking to the door. We assume that a ground jump
using this shortcut must reach the deep band, Y modulo 16 at
least five. From the usual Y = 176 takeoff, the slow jump reaches
164. Only the fast jump reaches 166, and its required launch depth
is incompatible with the [floor conditions](../Speedrun/PoleFall.lean).
This uses `Launch` as a premise for the last ground state.

[Rebound](../Speedrun/Rebound.lean) allows any initial vertical
speed on the final bounce. Gravity adds at least 30 subpixels per
tick before clipping. Since the grab must still be rising, 20
updates would require at least 30 × (1 + … + 20) = 6,300 subpixels
of rise. The model starts below 185 in screen Y and finishes at
162 or more. Hence at most 19 updates remain after the stomp.

The enemy position is bounded independently of random number
generation. Count the first horizontal move on the activation tick
and allow any initial fractional byte. At the stomp allow Mario
12 whole pixels ahead plus the full fractional byte. The observed
Bullet Bill box extends to X + 13 and Mario's starts at X + 3.

* For rightward Bullet Bills the origin is at most X = 3056.
  Mario must already be at least 40 pixels ahead when movement
  starts. Speed is bounded by 1.5 pixels per tick. Earlier origins
  may activate earlier. Lean checks the trade-off for every origin.
* A walking enemy may start as far right as X = 3248, up to
  256 pixels ahead of Mario, and gain half a pixel per tick.
* Any other enemy can be used if its X at the stomp is at most
  3385. This branch imposes no earlier speed or timing condition.

At most 2.5 pixels of Mario movement per tick after the stomp
then gives a grab no earlier than tick 1,478. This is a lower
bound, without a claim of exact earliest contact. The reference
projection uses activation tick 1,246 at X = 3056, a stomp at
tick 1,492 at enemy X = 3426 and a grab at tick 1,496. It checks
four vertical updates from Y = 173 + 248/256 to 165 + 88/256.

**Coverage remains conditional.** The model assumes these sources
cover the final stomp, that the final flight is uninterrupted and
that the near-side collision and movement projections apply.
A fast shell carried further right, another spawn or movement class,
a different release collision, an unusual launch or a shortcut
without an ordinary door, ground jump or rebound needs a separate
argument. The proof does not establish these exclusions from the
level data. It does not assume either movie's spawn timing.

## QuickNES checks

Use the [pinned core and aligned NTSC inputs](../tools/README.md).

```sh
nice ionice -c 3 lake build --quiet
nice ionice -c 3 uv run --no-project tools/check_rebound.py \
  "$core" "$rom" "$happy" "$maru" > /tmp/rebound.txt
```

The question was whether any sampled one-tick finish violated the
launch, movement, overlap or final flight bounds. One violation
would falsify the corresponding projection. For each movie compare
the restored suffix byte for byte with a fresh replay. From tick
1,160 branch 64 times, changing one to six inputs near activation
(seeds 0–31) or the pole (32–63). The first pass included some
unchanged inputs and counted 49 skips. After ensuring every edit
changes at least one input, the final results including controls are

| Entry | One-tick finishes | Other low grabs | Slides | Left play | Horizon |
| --- | ---: | ---: | ---: | ---: | ---: |
| HappyLee | 26 | 4 | 7 | 4 | 24 |
| Maru | 19 | 6 | 5 | 23 | 12 |

The horizon is tick 1,502, with a further frame for the door check.
All 45 one-tick finishes used the same activation, stomp and grab
ticks. These overlapping traces provide little diversity in timing.
The test checks a subset of the model premises and reports outcomes,
including exits before contact. It does not enumerate enemy paths.

As a separate sensitivity test, change only the Y byte after each
reference grab. At 162, 163 and 164 the next frame snapped to 160
and the star task stayed at zero. At 165, 166 and 167 the task
became two. These RAM edits check the local threshold in the two
sampled states. They are not input movies.
