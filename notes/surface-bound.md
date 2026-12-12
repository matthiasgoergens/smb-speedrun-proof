# NTSC World 1-1 surface route

The surface route can avoid both pipe loads. This changes the clock
phase, so its deadline can be **1833**, two frames before the end
of the pipe route's reference arm bucket. The old 1814 deadline
applies to the pipe route on its observed grid only.

`Route.surface_no_improvement` uses the stronger [opening bound](dash.md)
and allows any number of stalls. At tick 32 the position is at most
20016 subpixels. Even reaching x = 3152 before the flagpole snap
requires at least 1262 movement ticks. With at most 53 stage-timer
decrements by then, the ordinary countdown and raise need at least
348 + 33 more ticks. The total of 1643 enabled ticks after frame
194 exceeds the surface deadline of 1639 enabled ticks. Longer
movement cannot help because each extra timer decrement costs at
least one tick. The approach threshold, movement constraints and
ordinary sequence are assumptions about the emulator.

## Earlier estimates on the pipe route's grid

From the observed opening controllable state on QuickNES frame 194 at
x = 40, allow full speed of 2.5 pixels per frame immediately. Reaching
the flagpole probe at x = 3158 then needs at least 1248 ticks. Give the
surface route zero cost for the flag slide and castle walk. Charge only
the remaining units of the displayed countdown and 32 flag-raise
ticks. Even this optimistic route cannot arm the timer before
**frame 1822**. This exceeds the [pipe deadline](world11-exit.md)
but is insufficient for the surface route on its own clock.
At any later pole frame the countdown can save at most one unit per
24 ticks, so waiting at the pole is covered by the same bound.

`surface_misses_ntsc_deadline` checks that argument for any transition
relation whose net forward step is at most 640 units of 1/256 pixel.
The horizontal integrator uses the speed byte's signed high nybble
and carries from the shifted low nybble. Lean proves that this is
equivalent to adding 16 units for each step of the signed speed byte.
A single correction from `ImpedePlayerMove` using the same speed
also preserves the bound. Its positive one-pixel correction requires
nonpositive speed.
[ROM disassembly](https://www.6502disassembly.com/nes-smb/SuperMarioBros.html)

The cartridge-level gap is proving that every path staying on the
surface meets the opening, pole, net movement and countdown premises.
The motion lemma covers one background correction and excludes
additional position writes. The time estimate uses the usual
flag-task sequence and the rate of the stage timer. It requires a
separate argument for clock-grid changes or a bypass of the flag
sequence. It leaves the bonus-pipe route to a separate search.

## Generated controller samples

The experimental unit is a 600-tick input suffix from one of two fixed
roots. The question is whether the Lean integrator predicts exact
displacement in ordinary control and whether the observed net
movement can exceed the cap, including side collisions. Seeds 12–23
were used at frame 194 and at frame 515. The latter is before the
bonus-pipe entry. Down is disabled to sample surface paths. Rows
outside control are excluded. For the exact arithmetic comparison,
both adjacent rows must have left/right collision bits set and the
game frame must advance. The ROM can update position or speed outside
that scope. The net cap scan includes every sampled control row.

```sh
nice ionice lake env lean --run tools/motion-model.lean > /tmp/smb-motion-model.csv
nice ionice uv run --no-project tools/check_motion.py --model /tmp/smb-motion-model.csv \
  --core /path/to/quicknes_libretro.so --rom 'Super Mario Bros. (World).zip' \
  --movie /path/to/happylee-supermariobros,warped.fm2
```

The experiment compared 11,568 net control steps, including 173
rows with a side collision bit cleared. No net step exceeded
640 units. All 5,858 integrator comparisons matched, including
negative displacement. The later root exercised the full cap,
as shown in the [per-seed observations](surface-observations.txt).

## From three RAM bytes to one displacement

The player wrapper and movement routine occupy the same 68 bytes
at NTSC `$bf09` and PAL `$bf0e`. When `$070e` is nonzero the wrapper
returns immediately. Otherwise it sets X to zero. The movement code
splits `$57` into a fractional increment and a signed pixel increment.
It saves the carry from adding to `$0400` with ROL and PHA, restores
it with ROR, adds to `$86`, then propagates that carry into `$6d`.
PLA retrieves the fractional carry for computing the return value.

`PlayerX.move_correct` proves that the projected byte operations agree
with the integrator modulo 2²⁴ for all four input bytes. It also checks
the signed pixel change returned in A. `PlayerX.playerMove_cap` includes
the wrapper and assumes speed ≤ 40 and no borrow through page zero.
The [NTSC cartridge proof](dash.md#checking-movement-code-against-a-local-cartridge)
checks the [translation](../Speedrun/MoveModel.lean) against the supplied
bytes. It accounts for all page, pixel, fraction, speed and spring
bytes and arbitrary initial X. The PAL comparison below uses py65.

To check that translation, run each supplied routine in py65 with
decimal mode off. Each case compares the three output bytes and A
with Lean. All 65,536 speed and fraction pairs use page and pixel 255
for nonnegative speeds and zero for negative speeds. Incoming carry
alternates with fraction parity. Another 256 calls exercise the bypass
with `$070e = 255`. All 65,792 calls matched on each cartridge. Changing
CLC to SEC before the fractional addition increased the zero-speed
control by one subpixel on each. The CSV preserves each input and
expected result. This checks isolated calls, leaving frame scheduling
and other RAM writes outside the comparison.

```sh
nice ionice lake env lean --run tools/player-move.lean > /tmp/smb-player.csv
nice ionice uv run tools/check_player_move.py /tmp/smb-player.csv \
  'Super Mario Bros. (World).zip' 'Super Mario Bros. (Europe).zip'
```

## Horizontal speed invariant

`Velocity.friction_bounded` proves that applying the projected
`ImposeFriction` routine to a speed in range preserves the range
−40 to 40 on NTSC or −48 to 48 on PAL. It quantifies over all 256
force bytes, four masked directions and all modelled table selections.
It models CMP via the sign of the wrapped difference, including the
case where adding to a negative velocity crosses zero. Both buttons
set after collision masking select the addition path.

The model allows the run, walk and water table rows independently on
every step. In `X_Physics` the airborne path selects run or walk.
Grounded water selects the water row. The other ground paths select
run or walk. The entrance override changes only the right cap.
The PAL high adder starts at one, the NTSC high adder at zero.
Turning doubles the two-byte adder. The proof assumes this table
selection and the normal entry points. Other writers of speed and
physics parameters require separate analysis.

The differential test uses py65 with decimal mode off. It calls
`$b51c` with grounded state and then `$b5cc` with an independently
chosen directional mask. These independent choices exercise routine
behaviour even when a pairing is unreachable in play. Each CSV row
gives PAL flag, table row, running flag, entrance override, turn,
speed byte, force byte, mask and predicted output speed and force.
The Cartesian product uses every in-range speed, force 0, 1, 127
and 255, and all values of the other fields. All 31,104 NTSC and
37,248 PAL calls matched. A second pass seeds the physics registers
from the cartridge tables and calls the friction routine directly.
It covers each raw lateral input and collision mask combination, checking
speed, force, absolute speed, A and which RAM locations were written.
All 248,832 NTSC and 297,984 PAL calls matched. Four mutations on each
cartridge tested carry, borrow, direction selection and collision masking.

The [NTSC friction proof](../Speedrun/FrictionModel.lean) relates the
entire RAM image at RTS to the arithmetic model. It allows any speed and
force bytes, requires a nonnegative right limit and assumes the masked
input fits in two bits. It does not depend on the py65 test results.

```sh
nice ionice lake env lean --run tools/friction.lean > /tmp/smb-friction.csv
nice ionice uv run tools/check_friction.py /tmp/smb-friction.csv \
  'Super Mario Bros. (World).zip' 'Super Mario Bros. (Europe).zip'
```
