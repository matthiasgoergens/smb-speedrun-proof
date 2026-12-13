# Large resets after landing in NTSC 4-2

Can Mario gain more than 64 subpixels and finish with a nonpositive
horizontal speed byte within six updates of landing? **Yes.** In
HappyLee's original replay, two head collisions reversed the vertical
speed on the first update after landing. The foot routine then pushed
Mario forward by a full pixel on seven updates in the tested range.

## Replay

Use two clean checkouts of
[QuickNES_Core](https://github.com/libretro/QuickNES_Core)
at `26bb785c9deddb66a17717b21bb4e328f03ade32`. From the proof repository,
set `mask` and `gap` to their directories, `rom` to the World NTSC ROM,
and `maru` and `lee` to `maru-rtarules.fm2` and
`happylee-supermariobros,warped.fm2`.

```sh
nice ionice -c 3 git -C "$mask" apply --unidiff-zero \
  "$PWD/tools/quicknes-mask.patch"
nice ionice -c 3 make --directory="$mask" --jobs=4
nice ionice -c 3 git -C "$gap" apply --unidiff-zero \
  "$PWD/tools/quicknes-gap.patch"
nice ionice -c 3 make --directory="$gap" --jobs=4
nice ionice -c 3 uv run --no-project tools/check_landing_resets.py \
  "$mask/quicknes_libretro.so" "$gap/quicknes_libretro.so" "$rom" "$maru" \
  > /tmp/landing-maru.tsv
nice ionice -c 3 uv run --no-project tools/check_landing_resets.py \
  "$mask/quicknes_libretro.so" "$gap/quicknes_libretro.so" "$rom" "$lee" \
  > /tmp/landing-lee.tsv
```

From frame 6,783 of each movie, replay 24 updates with the original
inputs, 16 held masks and 64 input sequences seeded 420240–420303.
The two cores must agree on RAM and shared events. Both seed batches
repeat the original and held controls. Count them once after checking
that their observations match. The TSVs retain all 3,888 updates.

## Results

Restrict exits to pixels 463–478. Age zero is the ordinary landing
path through `$DD47`. Each column counts large resets over updates,
counting overlapping windows once per update within that column.
The second window uses the most recent strictly earlier landing.

| Movie | All in range | Ages 0–5 | Ages 1–6 |
| --- | ---: | ---: | ---: |
| Maru | 0 / 1,810 | 0 / 114 | 0 / 110 |
| HappyLee warped | 110 / 1,909 | 7 / 821 | 7 / 802 |

The same seven resets appear in both windows. At tick 8, the head
path through `$DCF4` changed vertical speed from −992 to +288 subpixels
per update before the foot probe. Resets followed on ticks 8–10.
At tick 12, the block routine at `$BCED` changed −992 to +32.
Resets followed on ticks 12–15. The next push exited beyond pixel 478.

Of the 935 updates at ages 0–5, 373 had negative vertical speed at
the feet and 555 had nonnegative speed at offsets 0–4. Only the seven
resets had nonnegative speed at offsets 5–15. None of the 924 updates
with alternative inputs in that window produced a large reset.
The trials share two starting states. They show why a proof must
account for head collisions and leave other reachable states open.

## Branching at the two landings

In the original batches, 73 in-range landings moved Mario back at
least 160 subpixels with a nonpositive exit speed byte. Three ended
the trace. Only two of the other 70 had an immediate head collision,
both on the original HappyLee stream. To test more reversals, keep
the movie inputs through each landing and vary the remaining inputs
using the same held masks and seeds. The unmodified control remains
in each batch. Repeating the original batches with `--keep 0` produced
byte-identical TSVs.

```sh
nice ionice -c 3 uv run --no-project tools/check_retreat_bounds.py \
  /tmp/landing-maru.tsv /tmp/landing-lee.tsv > /tmp/bounds.tsv
nice ionice -c 3 uv run --no-project tools/check_landing_resets.py \
  "$mask/quicknes_libretro.so" "$gap/quicknes_libretro.so" "$rom" "$lee" \
  --keep 7 > /tmp/keep7.tsv
nice ionice -c 3 uv run --no-project tools/check_retreat_bounds.py \
  --tick 7 /tmp/keep7.tsv > /tmp/bounds7.tsv
nice ionice -c 3 uv run --no-project tools/check_landing_resets.py \
  "$mask/quicknes_libretro.so" "$gap/quicknes_libretro.so" "$rom" "$lee" \
  --keep 11 > /tmp/keep11.tsv
nice ionice -c 3 uv run --no-project tools/check_retreat_bounds.py \
  --tick 11 /tmp/keep11.tsv > /tmp/bounds11.tsv
```

For each immediate reversal check every available prefix of the next
14 updates. Tick 11 leaves only 13. The unit here is a prefix, and
prefixes of one branch overlap. The checks include the local loss
budget starting with the retreat, the horizontal count inequality,
absence of a qualifying four-speed run and a linked fall to every
large reset in the prefix. They do not test the opening or recovery
clocks. Keep out-of-strip prefixes as controls.

| Landing | Reversals | Prefixes | Passing local checks | Largest passing gain |
| --- | ---: | ---: | ---: | ---: |
| 7 | 49 / 81 | 686 | 90 | 768 subpixels |
| 11 | 35 / 81 | 455 | 94 | 1,312 subpixels |

All 184 passing prefixes respected the
[post-bump bounds](four-two.md#a-single-retreat-followed-by-a-head-collision).
Thirteen were outside the strip. Of the prefixes exceeding the
respective distance bounds, all 35 after tick 7 and all 50 after
tick 11 failed the linked fall check. After tick 11, 38 of those
50 still met the local loss budget. All 38 had left the strip.
On the original stream the thirteenth update after tick 11 also
violated the count inequality. It had a qualifying four-speed run
starting at tick 19, outside the quiet drift assumption.

## Changing the landing inputs

What happens if Mario holds Left on the landing update itself?
A leftward speed byte could avoid the one-pixel backwards
correction. The [mask argument](four-two.md#interruptions-at-the-second-room-clock)
depends on what the preceding push did to the collision mask.

Use the unmodified QuickNES core at the revision above for the
movie branches. The second check uses only py65 and the World ROM.

```sh
nice ionice -c 3 uv run --no-project tools/check_landing_pairs.py \
  "$core" "$rom" "$lee" --follow /tmp/pipe.csv \
  > /tmp/pairs.csv 2> /tmp/retime.log
nice ionice -c 3 uv run tools/check_landing_mask.py "$rom" > /tmp/mask.txt
```

The first test branches immediately before tick 7 or 11. For
each landing it varies all 256 two-update combinations of A, B,
Left and Right, then restores the movie inputs. Positions are
packed in 256ths of a pixel. At tick 39, 21 updates after the
reference exit, the control is at 127056 with camera lead 132.
Control replays before and after each search match a power-on
replay on every sampled field. Indices 0 and 257 are controls.

| Landing tick | Negative landing speed | Ahead at tick 39 | Greater camera lead |
| --- | ---: | ---: | ---: |
| 7 | 0/256 | 16/256 | 0/256 |
| 11 | 0/256 | 16/256 | 0/256 |

Every improving pair gained 16 subpixels. With the original
suffix, none of the 32 individual edits or 256 combinations
entered the pipe by frame 7,190. The control entered on 7,170.
The two sets of CSV observations matched byte for byte on a
second run. These are branches from just two starting states.

### Three alternative full-game ties

The exploratory power-on runs showed the extra distance put
Mario across the next collision threshold on frame 6,998.
The reference exits at 237296 (pixel 926 and fraction 240)
with speed byte 40. Adding 16 or 32 to that position would
reach pixel 927. The observed exits were 237056 or 237072 with speed
byte zero. Delaying Right by one update per edit consumes the
gain before this collision.

Use QuickNES frame numbers after the two initial neutral rows.
At either or both frames 6,790 and 6,794, replace the input with
Right, then use A+Left on the following frame. Move the Right
press from 6,984 to the indicated frame while keeping A held.
Leave all other inputs unchanged. The script tests the four
edit choices against delays of zero, one and two updates from
power-on. All four rows below reached the axe on frame 17,865.
The other eight combinations did not reach it by the end of
the movie plus 180 neutral updates.

| Landing edits | X at 6,822 | Right frame | Pipe frame |
| --- | ---: | ---: | ---: |
| Neither | 127056 | 6,984 | 7,170 |
| First | 127072 | 6,985 | 7,170 |
| Second | 127072 | 6,985 | 7,170 |
| Both | 127088 | 6,986 | 7,170 |

### Why synthetic leftward landings were possible

An exploratory fixture starting just before the landing with
the full mask allowed leftward motion and five successive pushes
after a fresh brick bump. It omitted the preceding collision.
The paired test now starts one collision earlier and runs the
NTSC background routine, followed by two player updates from
$B0E9 to $B15D. It omits the intervening game services. The first
correction ends at pixel 472 or 473 with fraction 240. The landing
row is 144 or 160, with tile $52 or $23 above. Each configuration
uses all 256 saved pad bytes at landing and A+Right next.

With the actual mask ($FD), none of 2,048 cases had negative
horizontal speed at the landing. Restoring just Left ($FF)
produced 512 negative results, all followed by a gain over 64.
The unmodified fixtures also had 512 gains over 64 after landing,
but paid for a backward correction first. This test distinguishes
the local mask effect from the possibility of a head bump.
It cannot establish which synthetic states are reachable.

### Which 4-2 drifts need a landing check?

[deepPrice](../Speedrun/DeepPrice.lean) considers a main room of at
most 576 ticks, an impact in [466, 469), and release at or beyond
pixel 479. Pixel 478 suffices if Mario enters the pipe at pixel
1349 or beyond. At 575 ticks or fewer, pixel 477 suffices. The argument
assumes the opening, impact, movement, approach and pipe recovery
conditions in the theorem.

The drift loses at most 511 subpixels against one pixel per move.
Among the first ten moves, pair 1 with 8, 2 with 9 and 3 with 10.
At least one pair has both gains above 64 subpixels, since three
misses would cost at least 576. For a nine-move drift the loss
is at most 255, so the first two pairs suffice. [deepGate](../Speedrun/DeepGate.lean)
also checks the horizontal range for the intervening probes.

If the loss exceeds 463, the room must take 576 ticks or use
the 477 cutoff at 575 ticks. Impact occurs at tick 200 and ends
in the final 48 subpixels of pixel 468. Release occurs at tick
211, 212 or 213 for cutoffs 477, 478 or 479 respectively, in the
first 48 subpixels of the cutoff pixel. These are necessary
conditions. The [global proof](warps.md#which-late-releases-still-need-a-collision-explanation)
adds local collision checks and bounds shallower releases.

### Can two small moves lead to seven pushes?

[EdgeDirection](../Speedrun/EdgeDirection.lean) examines moves
two and three of the exceptional nine-move case. Move two ends
before pixel 469. Under the column and side checks there is no
forward correction there. The positive ordinary movement writes
Right to $45 at $B141. Move three must gain at least 241 subpixels.
A foot correction can add 256, but a negative speed byte would
already have cost at least 16. A zero speed byte preserves Right.
The transfer at $DD3D then selects the wrong side for a forward
correction. This needs the saved direction to survive between
updates and the observed movement and collision paths to agree.

```sh
nice ionice -c 3 uv run tools/check_edge_direction.py "$rom" > /tmp/edge.txt
```

The py65 fixture starts at X = 468 + 48/256 with speed byte two.
It runs the second direction update, omits the remaining services
of that frame and runs the next player update through collision.
The sweep covers all 256 saved pad bytes at heights 120 and 136
with each facing direction. None of 1,024 unmodified cases gained
241 subpixels. Changing $45 to Left before acceleration gave 128
forward pushes but also changed some speeds. Changing it only
after acceleration gave 128 pushes with identical input speeds
to the direction update. The other 896 matched the unmodified
case in every recorded output. Two fresh processes gave identical
rows across all three conditions. The test uses synthetic states
and does not establish power-on reachability.
