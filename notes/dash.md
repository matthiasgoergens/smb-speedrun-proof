# First-room pipe window in 368 NTSC movement ticks

`Speedrun.World11.Dash.pipe_optimal` proves that the least time to put
both horizontal foot probes in the pipe columns is **368 ticks** under
[Dash.Step](../Speedrun/Dash.lean). The target is the half-open interval
[234496, 236800) in 1/256 pixels. The proof includes a
[checked witness](../Speedrun/DashWitness.lean). At step 367 even the
upper bound reaches only 234416, missing by 80 subpixels. The QuickNES
witness reaches 234512 at step 368, 16 subpixels inside the window.

This closes the eight-tick gap in the [relaxed estimate](pipe-search.md)
by adding hypotheses about opening acceleration and facing direction.
It is independent of the Rust search. The emulator supplies the witness
and tests the hypotheses. Universal inclusion of emulator paths remains
open, including possible unusual entrances, collisions, lag and pauses.
The target tests horizontal position only. The witness actually enters
the pipe, but the theorem omits vertical alignment and Down. Other room
exits and the remaining rooms require separate arguments.

## Why the constraints matter

Tick zero is QuickNES post-frame 194 at x = 40 with zero packed
velocity. Count movement calls. The first 32 occur on unobstructed
ground or in the air above it. The model assumes no forward pushes
there. It charges at most 16 subpixels per positive speed unit. After
tick 32 only the 640-subpixel net cap is required.

Velocity is 256 times signed speed plus the force byte. At rest the
opening direction is zero and facing is right. The first gain can be
304, twice the walking adder. The speed-25 threshold for running in
the air corresponds to 6400. The following constraints come from
reading the NTSC routines, with the remaining translation obligations
made explicit in `early` and `late`.

* On the ground, running can add 228 facing right and 456 when
  turning. Accelerating right with the running table normally sets
  facing right. Both directions can select rightward acceleration
  while storing a different facing value, but use the walking table
  when moving right. Below speed 11 (2816 packed), a direction
  mismatch can clear speed and force in `GetPlayerAnimSpeed`. The
  early rule allows small results up to 711 (255 + 456), tightened
  to 532 on the second tick. The second tick has yet to build up
  running speed or a positive speed with a non-right moving direction.
* In a low-speed jump, facing is preserved. The early walking adder
  is 152 or 304. The high byte clips to 24 so the result is at most
  6399. A non-right jump cannot start on tick one since jumping skips
  the ground facing update. If started on tick two or later it cannot
  resume grounded movement before tick 23. The landing call itself
  still uses airborne movement.
* After tick 22 the model allows immediate new jumps. Above the
  walking cap, switching from right to another facing costs at least
  152. Keeping the doubled running gain in the air requires an
  incoming speed of at least 25. After tick 26 the bound only uses
  the [456 acceleration inequality](surface-bound.md).

Lean checks that these transition inequalities preserve the velocity
ceilings by induction. At step 32 the resulting position ceiling is
20016. The witness is at 19984. Even giving the ceiling full running
speed thereafter leaves it short at 367.

## Vertical check

[Jump.landing](../Speedrun/OpeningJump.lean) proves a lower bound of
21 movement calls from launch through landing, assuming a floor at
the launch height or lower and ordinary vertical updates. It bounds
the position increment by current velocity and the next velocity by
adding the maximum applicable gravity. The jump origin test keeps
the initial gravity small even if A is immediately released.
The three NTSC non-swimming rows after merging duplicates give the
following upper bounds in units of 1/256 pixel, positive downwards.

| Absolute speed | Launch | First gravity | Later gravity | Height change at tick 20, upper bound |
| --- | ---: | ---: | ---: | ---: |
| 0–15 | −1024 | 32 | 112 | −720 |
| 16–24 | −1024 | 30 | 96 | −3494 |
| 25 and above | −1280 | 40 | 144 | −216 |

This lemma supports the jump hypothesis. It does not prove that
every emulator step projects to `Dash.Step`.

## Emulator checks

Use the [QuickNES setup](../tools/README.md) and the NTSC World ROM.
The test unit is an opening input sequence. Any failed step,
reference projection mismatch or early landing fails the check.

```sh
nice ionice lake build
nice ionice uv run --no-project tools/dash_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 > /tmp/dash.txt 2> /tmp/jumps.txt
nice ionice lake env lean --run tools/dash.lean /tmp/dash.txt
```

The first file records each case, tick, position, packed velocity and
class. The second records each tap, absolute launch speed, displacement
and velocity after 20 calls. The reference contributes 368 steps.
Another 576 openings start independently from power on with Start
on row 40. They include taps on ticks 1–32 with two choices of initial
direction mask and generated directional holds with seeds 0–511.
Start is excluded during movement. The first pass with seeds 0–255
classified landing by post-state only. That failed at tick 22 on the
reference and tap2-192. Counting the landing call as airborne fixed
both and also passed on fresh seeds 256–511. The full run matched
18,800 horizontal steps. All 64 taps passed the first 20 vertical
checks across the three classes. The speed cap reduced the fast tap
displacement to −728. The observations are deterministic checks,
with no statistical extrapolation to arbitrary inputs.
