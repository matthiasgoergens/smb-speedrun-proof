# Where can Mario enter the World 4 pipe?

[Wall.lower](../Speedrun/Wall.lean) now derives the return distance
from the pipe contact instead of imposing X < 2,861 directly.
[Mouth.bounds](../Speedrun/Mouth.lean) uses a single horizontal
position for the foot probes, warp destination and travel bound.
The coordinate is sampled at contact, before any later side push.

The enterable vertical pipe objects in the 1-2 stream have left
columns 103, 178, 182 and 186. The two-page block buffer repeats every
32 columns. [Lip.column](../Speedrun/Lip.lean) proves that a left
pipe lip ($10) can only come from one of those columns modulo 32
under the [write rules](#which-writes-can-create-a-lip). This allows
stale tiles from earlier pages. No restriction on right-lip locations
is needed.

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
samples to $01 and $00, and a valid buffer history for that row.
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


## Which writes can create a lip?

The global model uses [Mouth.Contact](../Speedrun/Mouth.lean).
Start with clear memory and two empty replacement slots. Allow
arbitrary writes of bytes other than $10 at any address. For
renderer writes, allow an enterable pipe at any decoded pipe start
or a decorative pipe anywhere. The first column of an enterable
pipe is the only one of these cases that produces $10. The filter
keeps a tile or clears it. The two banks each hold 13 rows of 16
bytes, so a store to a different row or column cannot alias the
target cell within those bounds.

A slot may save any cell and replay it later, including after
another column has reused that part of the buffer. The slot must
restore its value to the same address. Lean proves the column
invariant simultaneously for the live buffer and both saved
values. It allows an arbitrary number of overwrites and restores.

The local cartridge checks cover four parts of this argument.

* `drawLip` checks the table lookup and staging store at $992C for
  both columns of both types of vertical pipe.
* `stage` checks the palette-dependent filter, including the value
  and row offset passed to the indirect store at $94F7.
* `bufferOffset` checks the low and high pointer bytes for all 32
  columns using the ROM address helper.
* `saveCell` and `restoreCell` check the two slots' address fields
  at the original read and the delayed replacement.

The open problem is accounting for every possible execution. These
local checks assume correct dispatch, row and column synchronisation,
non-pipe sources that do not introduce $10, and no corruption of
saved addresses or values. The proof does not establish those
assumptions for all ROM traces.

### Replaying the write audit

Apply the [instrumentation](../tools/quicknes-lip.patch) in a separate
checkout of the [pinned QuickNES revision](../tools/README.md).

```sh
nice ionice git apply --unidiff-zero /path/to/tools/quicknes-lip.patch
nice ionice make --jobs=3
```

From the proof repository run

```sh
nice ionice uv run --no-project tools/check_lip.py \
  /path/to/patched/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee.fm2 /path/to/maru-rtarules.fm2 > /tmp/lip-writes.txt
```

The [audit](../tools/check_lip.py) uses the same 67 streams as the
[warp experiment](warp-gate.md#replay-results). It starts from the
cleared buffer 35 frames before control. It compares each store's
old value with the reconstruction, checks staging and address rules
and compares the full $0500–$06AD range after every frame through
pipe entry, room reset or the horizon. Synthetic controls reject a
shifted pipe, an unexpected staging source, a wrong row address and
a redirected restore. They accept restoring a saved lip in place.

There were 163,904 renderer writes, including 180 left lips, 401
block saves, 401 replacements and 600 other block-buffer edits.
The counts include repeated prefixes. No check failed. Running
`check_warp.py` on the original and instrumented cores gave identical
per-frame output. This comparison covers the logged parser fields.
