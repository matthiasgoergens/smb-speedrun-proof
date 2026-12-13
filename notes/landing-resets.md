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
