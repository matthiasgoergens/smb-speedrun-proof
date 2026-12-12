# Ordinary NTSC pipe transfers

[Transfer.lean](../Speedrun/Transfer.lean) derives the two lower bounds
used in [the joint route budget](world11-exit.md). Count from the first
frame in engine 3 or 2 to the next frame in engine 8.

| Destination | Countdown | Setup | Entrance | Missed update | Video ticks |
| --- | ---: | ---: | ---: | ---: | ---: |
| Underground | 48 | 25 | 17 | 1 | 91 |
| Surface | 160 | 25 | 96 | 1 | 282 |

## Can alignment save time?

The ordinary down entry stores 48. At the side pipe, X divisible by
16 skips the store to $06de. If the byte was cleared, DEC wraps it
to 255. Left alone this takes 256 calls. At other X values the game
loads 160 on screen page zero and 52 elsewhere. A side probe at
X + 2 or X + 13 in the first pipe column 208–223 implies page zero
if the screen's left edge has not passed Mario. A later reload of
160 before a decrement still leaves at least 159 calls. Lean proves
the lower bound by capping remaining work at the ordinary entry cost.

The first contact geometry, cleared byte on aligned entry and absence
of other writes or extra decrements are assumptions. Aliasing another
copy of the block buffer, a stale small timer at aligned X or a
different entrance could invalidate the argument.

## Area change

After expiry the model initialises the area, visits screen tasks
0, 1, 2, 3, 4 and 6, runs 12 column sets, visits tasks 9–12 and
performs secondary setup and spawn. This costs 25 enabled updates.
Underground, the first unsupported tick is followed by 15 gravity
updates and a readiness check. Mario reaches Y = 48 + 104/256
with speed 600/256. On the surface he rises from 240 to 144 at one
pixel per tick. Lean checks every earlier state for readiness.

[AreaClear.lean](../Speedrun/AreaClear.lean) counts the $90cc routine
with Y initially $4b. Its 1,868 iterations skip 160 stack addresses.
The routine alone costs 33,660 CPU cycles. Even the next vblank ends
by cycle 29,781 + 2,274 from the current edge under ordinary NTSC
timing. If NMI stays masked through the clear and the missed edge
costs an interval update, each transfer incurs at least one stall.
The witness uses a lower bound on the masked interval. It does not
locate the actual instruction within the frame.

The proof assumes ordinary dispatch, masking and timing, and the
listed screen and entrance states. The ROM checks isolate routines.
They do not establish reachability, uninterrupted execution or PPU
behaviour. The route proof also requires that progress charged to
enabled updates cannot continue during a clock freeze.

## Reproduce

Use the [QuickNES setup](../tools/README.md) with the World ROM.

```sh
nice ionice lake build
nice ionice lake env lean --run tools/transfer-model.lean --rom > /tmp/transfer-rom.txt
nice ionice uv run --no-project tools/check_transfer_rom.py \
  'Super Mario Bros. (World).zip' < /tmp/transfer-rom.txt
nice ionice uv run --no-project tools/transfer_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 \
  /path/to/maru-rtarules.fm2 > /tmp/transfer.txt 2> /tmp/transfer.log
nice ionice lake env lean --run tools/transfer-model.lean /tmp/transfer.txt
```

The QuickNES suite forks at entry and 1, 5, 12 and 24 ticks before
it. It varies holds, delays, opposing directions, replacements and
seeded sequences. Start and Select are excluded. Each trial shares
a prefix with a reference. Of 1,760 cases including four calibrations,
876 reached the approach horizon and two entered engine 11. Every
observed entry completed. All 193,643 rows across 293 descents and
589 returns agreed on countdown, task, columns, engine and interval
phase, plus position and vertical motion during the entrance.
The single unchanged phase was at tick 50 or 162. Side entries spanned
integer X = 195–197, so the aligned case requires separate testing.
Changing the first column counter from 11 to 10 failed at tick 50.

The py65 comparison matched all 2,638 Lean rows. It checks each loop
iteration and the total, both entry routines, all X bytes on pages
zero and one, and all initial countdown bytes with both destination
selectors. A second initial timer value checks that aligned entries
preserve it. Changing the page-zero prediction at X = 208 to 160
failed. The NMI prologue, pre-dispatch store and epilogue were
tested in isolation for all 256 mirror bytes. Earlier versions of
the harness missed the saved return address in the stack pattern
and counted DEX inside the final iteration. Both checks now use
the actual stack snapshot and the instruction boundary at $90e3.
