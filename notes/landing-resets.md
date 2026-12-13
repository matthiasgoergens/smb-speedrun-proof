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
