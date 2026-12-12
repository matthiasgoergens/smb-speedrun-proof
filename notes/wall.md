# Can a faster 1-2 wall clip save a bus?

[Wall.split](../Speedrun/Wall.lean) gives a minimum of **2,037 frames**
from 1-2 load to 4-1 control. It covers a coin detour and two families
of wall clips. The global proofs use this result. The [earlier
argument](warps.md#the-1-2-turnaround) used a checkpoint score of at
least 94,784. The new proof replaces that assumption with bounds on
the approach, recovery and reversal.

## Where the time goes

Let X be horizontal position in 256ths of a pixel, t the tick from
1-2 control and L the integer pixel lead over the left screen edge
15 updates after the last wall push. Assume reaching the warp requires
a peak position of at least 2816 + L pixels before returning to a
pipe position strictly below 2861. A pixel of extra lead adds two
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
