# Can a faster 1-2 wall clip save a bus?

[Wall.split](../Speedrun/Wall.lean) gives a minimum of **2,037 frames**
from 1-2 load to 4-1 control. It covers a coin detour, the roof and two
families of wall clips. The global proofs use this result. The [earlier
argument](warps.md#the-1-2-turnaround) used a checkpoint score of at
least 94,784. The new proof replaces that assumption with bounds on
the approach, recovery and reversal.

## Where the time goes

Let X be horizontal position in 256ths of a pixel, t the tick from
1-2 control and L the integer pixel lead over the left screen edge
15 updates after the last wall push. First consider a direct approach.
The [parser and warp register](warp-gate.md) require the screen
origin to reach at least 2,816 pixels. Assume Mario reaches at
least that origin plus L pixels. The [pipe contact proof](pipe-contact.md)
places entry strictly below 2,861 on a potential earlier bus. A pixel of extra lead adds two
pixels to the round trip.

[Freeze.cost](../Speedrun/Freeze.lean) proves that at the start of
braking, 640t + 512L − X is at least 90,512. The key is to compare
each of the 15 moves while scrolling is frozen with the move 15
ticks later. At most 19 extra sixteenths of a pixel per pair are
possible on the high approach and 14 on the low one. The unknown
position when scrolling resumes cancels in this comparison.

Both approaches allow the entrance fall, then full speed except for
walking and impact. They assume at least 112 pixels of lead at impact
and the same screen origin at impact and at the end of the freeze.

| Assumption | High | Low |
| --- | ---: | ---: |
| Walking moves charged before impact | 0 | 12 |
| Minimum ticks from first to last push | 14 | 7 |
| Minimum progress between pushes in pixels | 9.5 | 6.5 |
| Packed speed gain per recovery move | 304 | 228 |
| Additional credit available | 152 | 0 |
| Further acceleration-limited moves | 0 | 14 |

For 30 recovery moves the model bounds the increase in speed plus
unused credit. Spending credit allows a larger gain on one update.
The approach and drift conditions are inequalities on totals.

The reversal adds at least 14,208 units of lost distance relative to
full speed. Lean checks two ranges of residual airborne speed and a
ground skid followed by a jump. Using the same range on both sides
of the airborne turn matters. The combined penalty is at least
104,720. Entry by tick 1,272 would require strictly less than
640 × 1,272 − (2 × 2,816 − 2,861) × 256 = 104,704. The gap is only
1/16 pixel. The 21-frame clock then gives the split bound.

## Replay and limitations

Use the [QuickNES build and movies](../tools/README.md) with

```sh
nice ionice uv run --no-project tools/wall_sweep.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee.fm2 /path/to/maru-rtarules.fm2
```

The default replaces each of 26 inputs around first contact with
each of 16 masks. Append the indicated option for each additional
grid. Standard output records each edit and outcome. The test asks
whether any World 4 pipe entry by tick 1,340 violates the projection.
A miss says nothing about the validity of the bounds for later entries.

| Input grid | Trials | Entries | Uncovered entries |
| --- | ---: | ---: | ---: |
| HappyLee | 416 | 185 | 0 |
| Maru | 416 | 128 | 0 |
| Maru with `--retime ground` | 375 | 0 | 0 |
| Maru with `--retime air` | 280 | 0 | 0 |
| Maru with `--retime early` | 560 | 1 | 0 |

These are exploratory, related trials, including 26 unchanged
controls per base movie. The retiming grids grew out of the Maru
tick 1,088 edit. The crossing diagnostic uses the first X ≥ 2,784
pixels regardless of height. An initial height filter excluded
Maru's ordinary crossing and was removed.

Append `--verify` to replay Maru and the successful edit from
power-on. The edit uses simultaneous opposite directions, so it
belongs to the TAS experiment even though the base movie follows
RTA rules. The jump starts on tick 1,179, lasts 15 ticks and the
turn parameter is 1,224. [Retimed.same_bus](../Speedrun/Wall.lean)
checks the edited projection.

| Stream | Crossing tick | Score using lead at crossing | Pipe tick | First 4-1 control frame |
| --- | ---: | ---: | ---: | ---: |
| Maru | 1,164 | 95,696 | 1,283 | 3,979 |
| Edited | 1,162 | 94,528 | 1,287 | 3,979 |

The edited crossing falls below the old threshold. That observation
does not exclude a different checkpoint satisfying the earlier
existential hypothesis. It shows why using a single sampled crossing
as a universal bound would be unsafe. Neither the grid nor the Lean
witnesses establish that every controller stream must follow these
approach, camera and reversal rules.


## Backtracking before braking

[Scroll.loss](../Speedrun/Scroll.lean) lets the direct approach end
early and inserts any number of moves before the final braking
sequence. L in the peak condition can then be the smaller lead at
the end of those moves. Every pixel of lost lead costs at least
512 units of distance relative to full speed over this section.

A tiny left step can cross a pixel boundary. To account for rounding,
the proof carries twice the unused fraction of the pixel while Mario
moves left. [Scroll.approach](../Speedrun/ScrollFrame.lean) derives
the bound for arbitrary input lists in the horizontal model starting
with nonnegative velocity. This uses the NTSC friction and skid rules,
unwrapped coordinates and a translation of ScrollHandler with zero
platform displacement. The screen position and scroll inhibit flags
can vary on every frame. This part assumes no collision or off-screen
correction.

The global proof also accepts individual pushes and pairs of moves.
A fast impact can advance the camera before the game pushes Mario
back one pixel. Holding A alone after HappyLee tick 1,145 loses one
pixel of lead while advancing 384 units. This beats the single-step
inequality by 256. On the next tick the camera stays put and Mario
moves back 256 units. Over the pair he loses two pixels of lead and
gives up 1,152 units relative to full speed, 128 more than required.
Lean checks both the failure and the recovery in `paired_example`.

The pair rule assumes up to 384 units of net progress on impact,
at most one pixel of lead loss, then no camera advance and either
0 to 384 units forward or 128 to 256 units back, ending at rest or
moving right. This leaves open other collision patterns, including
a small leftward move immediately after a fast impact. Coverage of the peak
position condition and the final turn remains open.

### Checking the camera rule

Run [check_scroll.py](../tools/check_scroll.py) with the same four
positional arguments as the wall sweep. Each replay starts from
power-on. After ticks 1,145 and 1,185 of each movie, hold each of
16 A/B/Left/Right masks for 45 ticks and Right+B for 55. Include
one unchanged stream per starting point. Each output row records
the old and new state and the classification.

The first exploratory grid used 90 ticks from 1,145. It exposed 570
updates inconsistent with simple integration, including 25 fast
impacts where the score improved. Its final tick cut off one pair.
Extending to 100 ticks and adding the later start exposed seven
unchanged samples after pipe entry on the two original streams.
These are reported as transfers. The harness also rejects a truncated
impact and a deliberately altered camera coordinate.

| Movie and start | Left moves | Single pushes | Impact pairs | Transfer frames | Uncovered frames |
| --- | ---: | ---: | ---: | ---: | ---: |
| HappyLee 1,145 | 11 | 270 | 14 | 0 | 0 |
| HappyLee 1,185 | 122 | 132 | 0 | 5 | 0 |
| Maru 1,145 | 10 | 266 | 13 | 0 | 0 |
| Maru 1,185 | 190 | 134 | 4 | 2 | 0 |

The test checks camera amounts against the saved horizontal scroll
delta and checks the movement inequalities on 6,793 updates. It
includes moves beyond the ordinary braking point to exercise the
local rules. These related traces do not establish universal coverage.

## Over the roof

[Ceiling.lower](../Speedrun/Ceiling.lean) permits a checkpoint above
the roof at X between 2,720 and 2,800 pixels. Assume Mario stays east
of 2,720, and a left foot at X + 3 over columns 170 through 186
prevents Y from crossing from non-positive to positive. To enter
the pipe below, he must reach X ≥ 2,989 and return to X < 2,861
on any candidate earlier bus. Lean takes the last maximum, so the
path can reverse repeatedly. After the checkpoint assume
[ordinary horizontal motion](../Speedrun/Turn.lean), including the
braking and acceleration limits. Before it, charge only the opening
fall and net movement at the speed cap. This gives the same 1,273
tick lower bound as for the clips. Breaking through the roof or a
collision that changes horizontal motion could evade these assumptions.

Run the following with the World ROM and HappyLee movie from the
[replay instructions](../tools/README.md).

    nice ionice -c 3 uv run --no-project tools/check_ceiling.py CORE ROM HAPPY

The exploratory test replaces all inputs after tick 1,005. Mario
brakes on the lift, waits, then jumps onto the roof. From tick 1,239
the script checks the top row under his left foot while above the
roof, the horizontal updates and the checkpoint inequalities.
Of 16 braking starts checked through tick 1,360, starts at 1,320
through 1,333 kept Mario above the roof. Starts at 1,334 and 1,335
gave positive Y at 1,355 and 1,353 respectively. With the former,
jumping left at 1,390 and pressing Down from 1,404 entered World 4
at tick 1,437 at X = 2,860. Switching to Down at 1,391 entered
World 3 at tick 1,414. These are deterministic checks of one lift
approach. They do not establish universal collision behaviour.
