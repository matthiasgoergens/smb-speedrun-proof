# Power-on and level-entry timing

[Intro](../Speedrun/Intro.lean) proves that first control in 1-1
costs at least **194 QuickNES frames** under the screen model.
[LegClock](../Speedrun/LegClock.lean) uses this result for the
first interval and the same timing argument for later level cards.
The [ROM check](../tools/intro.lean.in) runs selected fragments of
the World NTSC cartridge in Lean's 6502 interpreter.

## Why Start on frames 32 through 40 ties

Begin at the end of frame 3 with interval phase 0. Assume that
normal screen transitions require at least one enabled tick each.
The projected title routine initialises the area, renders twelve
column sets and finishes its menu setup in at least 26 ticks.
Start can be acted on from the following tick. The ROM at $8245
combines both saved controller bytes and takes the Start branch
only for $10 and $90. This check concerns saved inputs. The
earlier edge filtering and demo timer still matter.

The title initialisation calls the memory clear twice. The first
uses Y = $6F and the second uses $4B. Assume NMI stays masked
through both calls and each takes at least the [shorter clear's
33,660 cycles](../Speedrun/AreaClear.lean). Even the end of the
second vblank fits inside the combined work. Count these two
missed rotations and a third at game area initialisation.
Extra stalls are allowed.

The ordinary game card takes at least seven enabled ticks to arm
the lives display. With phase p at arming and timer 7, the next
rollover takes p + 1 ticks and six more take 126 ticks. The
screen then needs at least 19 ticks to render twelve column sets,
finish setup and enter control. Thus the first possible completion
is 153 enabled ticks after a load request, rounded up until the
phase is 1. Counting the area's missed rotation gives the 154
in the [card rule](../Speedrun/WholeRun.lean). Additional delays
can be omitted when projecting the earliest completion.

For a cold start the request comes no earlier than enabled tick
27. The least eligible completion at or above 27 + 153 is tick
188. Including the three initial frames and three missed rotations
gives 194. Requests at ticks 27 through 35 all admit that completion.
At tick 36 the next possibility is 209, giving frame 215.

## What the local ROM proof covers

* [DecTimers](../Speedrun/DecTimers.lean) proves by induction that
  the full enabled loop from $8100 to $8119 updates the phase and
  lives timer as specified for arbitrary RAM with phase 0–20.
  It handles both loop lengths and the zero-timer branch.
* The generated `ScreenCode.expiry` theorem chains actual loop calls
  to the release check at $889D. Only phase and lives count must
  persist across calls. The other CPU state may vary freely.
  `ScreenCode.visit_iff` proves equivalence with the projected visit.
  `ScreenCode.optimal` and `ScreenCode.bus` check the startup minimum
  and card rule with this timer.
* Separate checks cover the column initialiser, decrement and
  wrap, display eligibility, timer arming, forced controller
  writes, pipe speed reset, timer reload and exit decrement.

Remaining assumptions include the reset alignment, normal task
dispatch and call boundaries, which frames enable timers, the
masked intervals, and the absence of unmodelled writes between
the checked fragments. The screen model omits work inside a task.
The analytical witness establishes attainability in the projection.
Replay tests reach the corresponding cuts with actual inputs.

## The longer pipe intros in 1-2 and 4-2

[PipeIntro](../Speedrun/PipeIntro.lean) replaces the ordinary final
control tick with a walk and another area load. Here are the tight
costs starting at the load request with phase 19.

| Work | Enabled ticks | Missed rotations |
| --- | ---: | ---: |
| Card through engine task 7 | 164 | 1 |
| Forced walk from X = 40 to first contact | 153 | 0 |
| Unaligned side movement through last reload | 22 | 0 |
| Countdown after that reload | 159 | 0 |
| Second setup, skipping lives display | 7 | 1 |
| Render and reach engine task 7 | 18 | 0 |
| Fall and enter control | 17 | 0 |
| **Total** | **540** | **2** |

Assume a first acceleration of at most 304, then 152 per tick,
with speed byte capped at 12. Even the fastest walk reaches only
146 + 224/256 pixels on tick 152. Assume first contact in the
interval [147, 147.75), and continued pipe collision until
alignment at 160. The side routine sets speed 8 while unaligned.
The horizontal force byte may start anywhere in 0–255. Allowing
all carries from adding 152 each tick, alignment still takes
at least 23 calls. The last unaligned collision reloads 160 on
page zero and the immediate decrement leaves 159. Leaving page
zero would allow 52 instead. The fall starts at Y = 32 with an
initial idle tick and gravity 40/256. The entry routine checks
Y ≥ 48 before moving. These movement and collision assumptions
remain to be justified for all cartridge executions.

### Checking the forced movement against the cartridge

[AutoPipe](../Speedrun/AutoPipe.lean) provides a second derivation
of the 542-frame bound. It tracks speed and fractional position
from a fixed initial state. The walk exits on update 334.
[AutoCode](../Speedrun/AutoCode.lean) proves the same exit time
using the selector, animation, friction and horizontal movement
routines. The local cartridge theorem is called `automaticPipe`.

This is a sequence of calls with prepared inputs. Each call allows
arbitrary unrelated RAM and registers. We still supply the caller's
ground, direction and collision state and model the response to
pipe contact. We have not proved continuous execution between calls.

The castle checker verifies the right side probe at Y = 176 on
page zero. At X = 146 it reads $05A9. At 147 and 160 it reads
$05AA. These boundary checks leave the tile contents arbitrary.
The emulator test checks that $05A2–$05A9 are empty and $05AA
holds $1F throughout the sampled walks. The gravity proof checks
the 15 successive vertical updates after the idle tick against
the ROM with the expected caller fields.

## Reproduction

Use the [pinned QuickNES setup and movies](../tools/README.md).
The [castle checker](world84.md#local-code-and-replay-checks) also
runs these ROM proofs and py65 checks for every pair of saved
input bytes and all 21 × 256 phase and screen-timer pairs.

```sh
nice ionice -c 3 lake build --quiet
nice ionice -c 3 uv run --no-project tools/prove_accel.py "$rom"
nice ionice -c 3 uv run --no-project tools/check_boot.py \
  "$core" "$rom" > /tmp/boot.csv 2> /tmp/boot.log
nice ionice -c 3 lake env lean --run tools/boot.lean /tmp/boot.csv
nice ionice -c 3 uv run --no-project tools/intro_samples.py \
  "$core" "$rom" "$happy" > /tmp/intros.txt
nice ionice -c 3 lake env lean --run tools/intro.lean /tmp/intros.txt
```

The cold-start sweep uses 692 generated schedules and no movie.
Of these, 115 reached control by frame 280. The first-control
frames were 194 (22), 215 (45), 236 (42) and 257 (6). Both ports
gave the same single-pulse windows. The Lean checker matched
36,685 title and gameplay states. It omits partial clears.

The second test follows HappyLee to five ordinary cards and both
pipe intros. For each pipe it also replaces the inputs with
neutral, all non-Start buttons, four seeded streams on both
ports and a 64-frame pause during the walk. The Lean checker
matched 9,648 observations across the 21 entries, including the
packed horizontal walk and vertical descent. The pause extends
elapsed time by 64 frames. These are paired tests with shared
prefixes. They cannot establish universal input independence.
