# Where can Mario enter the World 4 pipe?

[Wall.lower](../Speedrun/Wall.lean) now derives the return distance
from the pipe contact instead of imposing X < 2,861 directly.
[Mouth.bounds](../Speedrun/Mouth.lean) uses a single horizontal
position for the foot probes, warp destination and travel bound.
The coordinate is sampled at contact, before any later side push.

The enterable vertical pipe objects in the 1-2 stream have left
columns 103, 178, 182 and 186. The two-page block buffer repeats every
32 columns. Assume a left pipe lip ($10) on the sampled row can only
come from one of those columns modulo 32. This allows stale tiles
from earlier pages. No restriction on right-lip locations is needed.

* The feet sample X + 3 and X + 12. They must read $10 and $11,
  respectively, on the same row. Different values force different
  columns.
* The destination lookup can select World 4 only if the low byte of
  X is below 96. Combining this with the possible left lips gives
  **292 through 300 modulo 512** in whole pixels.
* The last such window before X = 3,300 is 2,852 through 2,860.
  The next starts at 3,364. From X = 40 at 2.5 pixels per update,
  1,272 ticks allow at most X = 3,220. Earlier copies of the window
  only increase the return distance. The subpixel part remains free.

## Checked instructions and assumptions

The [local ROM checks](warp-gate.md#what-the-local-rom-check-covers)
also verify the following properties.

* `contact` decodes pipe positions from the supplied object stream
  and checks the X restriction for every control byte using the
  ROM destination code.
* `footProbe` executes from $E3E8 through the column pointer helper
  for both feet and all three size and stance indices. It accounts
  for the carry into the page byte and alternate buffer banks.
* `pipeTests` executes $DEE8 up to the start of the pipe-entry setup.
  It requires Down and the two expected tile values.

[Foot.sampled](../Speedrun/Foot.lean) combines the address and test
contracts. It still assumes a shared row, the transfer of the two
samples to $01 and $00, and the restriction on where $10 can occur.
A write that creates another lip, a different path to the pipe setup
or a teleport bypassing the net travel charge could matter.
The [warp activation proof](warp-gate.md) separately addresses the
required camera position.

## Emulator checks

The 67 streams in the warp activation experiment check all 416
buffer bytes on every sampled in-room frame for $10 in unexpected
columns. No such tile appeared. The three World 4 entries also
matched the pipe tiles on their landing rows.

For a controlled test of the contact boundary, run

```sh
nice ionice uv run --no-project tools/check_mouth.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee.fm2 > /tmp/mouth.txt
```

[The harness](../tools/check_mouth.py) restores the state at 1-2
tick 1,279 for every trial. It sets the pre-movement X for a target
landing pixel, preserving the fractional part, approach speed and Y.
It tests both size flags, Down held or released, and every whole
pixel from 2,820 through 3,040. A second grid moves the left pipe's
two lip tiles 32 pixels right in RAM. These are synthetic states.
The test concerns collision behaviour, not controller reachability.

| Layout | World 4 | World 3 | World 2 | No pipe |
| --- | ---: | ---: | ---: | ---: |
| Original | 18 | 18 | 18 | 830 |
| Moved lip pair | 18 | 18 | 18 | 830 |

All 1,768 trials matched the predicted subroutine and world. Each
pipe accepted nine consecutive pixels per size with Down held. The
World 4 interval moved from 2,852–2,860 to 2,884–2,892. This gives
a concrete failure of the upper bound if arbitrary buffer edits
are allowed. Post-frame X matched the target for all entries. It
was one pixel higher for 104 misses, so the harness retains both
coordinates. Each output row records the shift in columns, size,
Down mask, target X, resulting X and Y, expected subroutine and
zero-based world, then the observed pair.
