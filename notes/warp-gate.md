# How far must 1-2 scroll to enable World 4?

[WarpGate.threshold](../Speedrun/WarpGate.lean) proves a lower bound
of **2,816 pixels** for the largest screen origin before the World 4
pipe in the projected parser. [Wall.lower](../Speedrun/Wall.lean)
uses this theorem. The peak Mario position relative to that origin
still depends on the [movement and camera model](wall.md).

## Counting columns

The initial display has 24 metatile columns. Starting a batch
subtracts 32 pixels from the scroll counter and pays for two more
columns. The eight tasks count down, with object processing on the
calls leaving 7 and 3 tasks. A column advances every fourth call.
Pauses, stalled gates and lost counter credit are allowed.

Write s for the camera origin, r for unspent scroll, c for the
unwrapped column and t for tasks remaining. Lean proves

```
r + 16 × (c + ceil(t / 4)) ≤ s + 16 × 24
c + ceil(t / 4) is even.
```

Decoding the two-byte object stream at $AC37 gives a lock in column
178 and warp text in column 198. An even column cannot use the
second object call in a batch. Processing 198 requires paying for
200 columns including the initial 24, so s ≥ 16 × 176 = 2,816.
The projected meter reaches equality. Moving the warp command two
columns earlier in a synthetic stream admits 2,784 in the same model.

## Can the pipe select World 4 earlier?

The warp text writes 4 to $06D6. An enemy can also increment that
byte. Lean allows either of two ways to account for the increments.

* Consume the ordinary lock and warp commands in order, at most
  once each. The enemy needs a lock and clears it on activation.
  This assumes no other source of locks.
* Allow arbitrary locks. The enemy stream at $A0D8 contains one
  potential spawn of type $34. Assume each record spawns at most
  once and activation removes the enemy. This covers extra locks
  when the player falls below the screen.

Both models start with zero warp control. They exclude unmodelled
writes, arbitrary enemy generation, stream rewinds and recycled
records. Before the text write the proof bounds the control byte
by 2, which suffices to exclude World 4 at every horizontal position.

## What the local ROM check covers

Use the [QuickNES build and movies](../tools/README.md). Run from
the repository root with your World NTSC ROM.

```sh
nice ionice lake build
nice ionice uv run --no-project tools/check_warp.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee.fm2 /path/to/maru-rtarules.fm2 > /tmp/warp.txt
nice ionice uv run --no-project tools/prove_accel.py 'Super Mario Bros. (World).zip'
```

[check_warp.py](../tools/check_warp.py) checks the PRG digest and
stream boundaries. It inserts local data and instructions into a
[temporary Lean file](../tools/warp-gate.lean.in). The kernel checks
the object and enemy projections and executes the destination lookup
starting at $DF0C. For zero control it must branch to $DF4A. For
1 and 2 it must reach $DF29 after the world store without selecting
World 4. A failed execution cannot satisfy these tests. A separate
positive control requires a successful World 4 store for control 4
and every low X byte below 96.

The same check verifies the scroll debit at $AF6F and column helper
at $92DB, assuming a valid column nybble and no page overflow.
[WarpMeter.parser_step](../Speedrun/WarpMeter.lean) connects the
existing task-counter proof to the meter. The larger ROM check
instantiates this result as `warpMeter`.

These local proofs still require correct initialisation, faithful
stream processing, no unexpected changes to the column or credit
by other helpers and a scroll counter funded by actual camera
motion. They do not prove that every CPU trace respects those
conditions or that every path to World 4 uses this lookup.

The same commands now check [the foot probes and pipe selection](pipe-contact.md).

## Replay results

The experiment asks whether any gate consumes unpaid scroll, any
command changes the register outside the model, or any World 4
entry beats the threshold. A single such event would matter.
Run both movies, the retimed Maru control and all 16 A/B/Left/Right
masks held for 45 ticks after tick 1,000 or 1,185 of each movie.
Follow each edit with Right+B through tick 1,340. Each of the 67
streams starts from power-on. The test observes the first room
until World 4 entry, room reset or the horizon. Output retains
individual frame observations.

| Outcome | Streams |
| --- | ---: |
| World 4 pipe | 3 |
| Fall followed by reset | 24 |
| Ordinary side-pipe transfer | 8 |
| Still in the room at the horizon | 32 |

There were 15 warp-text writes, 11 at scroll 2,816 and four at
2,817. Both unedited movies activated the text on tick 1,234.
The retimed edit activated it on tick 1,225. All three entered
World 4 with the camera at 2,816.

The initial late edits missed the fall-induced lock.
Adding the earlier edits exposed a lock at scroll 2,436 and a
subsequent increment on the neutral HappyLee variation. The game
sets the lock again while Mario falls. This motivated the separate
enemy accounting above. The harness continues checking the meter
during falls and checks for a World 4 transition after a room reset
through the horizon. The trials share prefixes and are coverage
checks, with no claim of independent sampling or exhaustiveness.

## Which warps can change the world?

The same command reads all 36 stage entries and both sets of pointer
tables for the 34 ordinary rooms. Python extracts streams from the
digest-checked PRG. [WarpRooms](../Speedrun/WarpRooms.lean) decodes
the world tags of row-14 enemy records and ignores bit 7 of the area
pointer. It allows any tagged transfer, even from a room the player
cannot reach. Lean checks that ordinary starts and transfers can
load each warp room only in the world shown.

| Area | World | Warp text column | Potential warp enemies |
| --- | ---: | ---: | ---: |
| $40 underground | 1 | 198 | 1 |
| $41 underground | 4 | 230 | 1 |
| $2F ground | 4 | 70 | 0 |

The other 31 rooms contain neither source in the decoded streams.
Synthetic controls check that a wrongly tagged transfer, an extra
text command or an extra enemy invalidates the certificate.

[WarpEdges](../Speedrun/WarpEdges.lean) allows repeated text writes
and arbitrary scroll locks. With a cleared register and at most one
activation per potential spawn, the possible non-zero values are
1, 4 and 5 in World 1, and 1, 5 and 6 in World 4. In particular,
a second activation before the text in 1-2 could select World 8
but violates the spawn budget. The separate lock-based proof also
rules it out when commands are consumed once in order and all locks
come from those commands.

The local theorem `textWrite` executes $96F2 up to $9705 and
checks the register write for arbitrary world and area-type bytes.
The theorem `storedHop` runs the active lookup from $DF0C to $DF29
for every low X byte. It proves the byte stored at $075F, plus one,
is a destination allowed by [Hop](../Speedrun/WarpRoute.lean).
That includes 36, the Minus World. The graph still assumes that
there is no way back from 36 to a finishing route.

This result assumes ordinary table indexing, correctly tagged loads,
a matching room type and world at each text write, the modelled
parser and spawn limits, and no other changes to the register.
It does not verify the Python extraction, all CPU paths into the
lookup, the subsequent area load or every write to the world byte.
