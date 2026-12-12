# When can the NTSC 1-1 castle walk take 125 ticks?

The [joint timing bound](world11-exit.md) gives the last room and
castle walk at most 355 ticks after subtracting timer drops, assuming
at least 111 movement ticks in the bonus room. A universal 126-tick
walk assumption would miss a case.

[Castle.improvement_cases](../Speedrun/Castle.lean) gives two
possibilities for an improvement with an ordinary dismount.

* The last room takes at most 239 ticks.
* The first room takes 368, the bonus room 111, the last room 240
  **or 241**, and the castle walk takes 125. At 241 the displayed
  timer drops an extra unit. Both lengths cost 230 net ticks.

The result excludes neither a castle skip nor a faster bonus room.
It assumes the ordinary sequence in `History.atDoor`. It does not
certify the ROM transition for arbitrary grabs.

## Dismount and acceleration

At the reference grab, horizontal speed and force reset. The pole
snaps X to 3161 while retaining the subpixel byte. Right is forced.
Two 24-tick waits for `ClimbSideTimer` move Mario by 14 and then
4 pixels to X = 3179 facing left. The walk then begins on the ground.
At the door the right side probe at X + 13 first reaches the solid
tile at 3280 when X reaches 3267. This is the pre-correction position.
The one-pixel push and clearing of collision bit 0 happen in the same
tick as the star-flag task starts.

The projected walk assumes this geometry, no earlier collision, an
expired running timer and ordinary automatic right input. Friction
uses facing and moving directions before the animation update.
The first adder is 208 if running was set or the recorded absolute
speed was at least 33, and 152 otherwise. A mismatch doubles it.
If moving left, the first tick gives zero whole speed and a skid
clears the fractional force on the following tick. The next adder
uses the updated running flag. By tick four, the adder is 152 and
the walking cap is 24. The model computes the resulting displacement
without modelling the rest of the CPU.

Lean checks the 76- and 77-tick displacements for all eight adder
and direction combinations. Even with the maximum fraction, 76
walking ticks cannot reach the door. For 77 walking ticks (125 total)
all of the following must hold, and together they suffice in the model.

* Moving direction (`$45`) differs from 2.
* Running (`$0703`) is nonzero or absolute speed (`$0700`) is at least 33.
* The fraction (`$0400`) is at least 48 if absolute speed is at least 28
  or running is set and direction differs from 1. Otherwise the
  fraction must be at least 176.

## Pole approach

[PoleHop.lean](../Speedrun/PoleHop.lean) models a small player rising
beside the solid base at Y = 172 and 168 before grabbing at Y = 164.
With integer speed zero or negative and launch X below 3158.75, the
two side checks leave negative velocity on any successful approach.
The final step either retains leftward direction or moves right with
a freshly recorded low speed and too little fraction for 125 ticks.
`slow_hop_deadline` therefore rules out the second timing case for
this launch region. The reference launches at X = 3158.5.

For a two-tick fast hop (Y = 171 then 166), `fast_hop_depth` requires
launch X at least 3156.375, or at least 3158 with nonpositive integer
speed. A grab there could bypass the usual dismount. The proof still
needs to exclude such launches with the required fast jump class.
The collision hypotheses use the small-player side probe, the
one-pixel correction and the 456 packed acceleration bound. See
the [earlier pole investigation](https://github.com/mrwatts88/smb1-tas/blob/f64848d9a9419161930ef735e66d3024da7722ac/docs/experiments/N3-flag-skip.md)
for the geometric argument and
[annotated disassembly](https://www.6502disassembly.com/nes-smb/SuperMarioBros.html)
for the movement routines.

## QuickNES checks

Each synthetic trial replays to an immediate 1-1 flag glitch and
changes only the four history bytes in emulator RAM at that instant.
It compares the first four packed velocities and the time to task 2
with executable Lean. The unmodified replay calibrates the timing.
The first sweep used directions 1 and 2. The expanded sweep covers
all four direction values, speeds 0, 11, 28 and 33, running 0 or 40
and every fraction on the 1/16 pixel grid. All 512 cases per replay
matched on HappyLee and Maru. Each produced 179 walks of 125 ticks,
253 of 126, 70 of 127 and 10 of 128. These RAM changes probe model
sensitivity. They cannot establish that an input sequence reaches
those states.

```sh
nice ionice lake build
nice ionice lake env lean --run tools/castle-model.lean > /tmp/castle-lean.txt
nice ionice uv run --no-project tools/castle_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 > /tmp/castle-happy.txt
nice ionice uv run --no-project tools/castle_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/maru-rtarules.fm2 --grab 1291 > /tmp/castle-maru.txt
cmp /tmp/castle-lean.txt /tmp/castle-happy.txt
cmp /tmp/castle-lean.txt /tmp/castle-maru.txt
```

A separate search uses controller inputs only from HappyLee's
post-frame 1283 state. It verifies RAM on each restore and compares
the reference before and after the search to a fresh replay. Each
CSV row gives the four-bit masks (A, B, Left, Right from low to high),
whether this is the reference, grab details and task timing. A miss
means no grab within the input window. On a miss the recorded RAM
fields refer to the last tested frame.

```sh
nice ionice uv run --no-project tools/hop_search.py \
  --core /path/to/quicknes_libretro.so --rom 'Super Mario Bros. (World).zip' \
  --movie /path/to/happylee-supermariobros,warped.fm2 --length 4 > /tmp/hops.csv
```

The three-tick run (omit `--length 4`) gave 512 immediate grabs out
of 4096 sequences. Extending to four ticks tested 65,536 distinct
sequences. The 11,392 grabs all retained moving direction 2.

| Grab frame | 126 ticks | 127 ticks |
| --- | ---: | ---: |
| 1286 | 6144 | 2048 |
| 1287 | 896 | 2304 |

The earliest task 2 was frame 1412. The other 54,144 sequences did
not grab by 1287. This search covers one launch state and input
alphabet. It leaves earlier changes to the run-up open.

## Falling into the base

[Castle.descent_deadline](../Speedrun/PoleContact.lean) rules out the
240 and 241 tick cases above for a class of rising grabs. Under the
same route, bonus and dismount assumptions, loading 1-2 before frame
1942 then requires a last room of at most **239 ticks**.

The player starts left of X = 3156. In the deep foot band Y = 165
through 175, descending at least four pixels per tick allows at most
three updates. The contact model allows moving left into a push to
the right. Such a push clears integer speed and masks Left, limiting
the next push. [PoleFall](../Speedrun/PoleFall.lean) bounds X on
landing and after any number of modelled floor updates by
3158 + 159/256. With recorded absolute speed at least 25, X must
still be strictly below 3158. This excludes a fast two-tick rising
grab. For a three-tick rise, [PoleHop](../Speedrun/PoleHop.lean)
excludes the history required for the 125-tick castle walk.

`motion_of_update` derives the speed inequalities from the NTSC
byte model for bounded initial speeds, allowing skipped friction
and a stale absolute speed. Contact geometry, the initial position,
vertical descent, floor behaviour and rising grab sequence remain
assumptions of this argument. The [gravity extension](descent.md)
addresses slower falls and earlier checks. Alternative grabs and
ways to bypass the castle sequence still need investigation.

### Emulator check

From HappyLee frame 1279 and Maru frame 1284, branch over all four
choices of horizontal input for each of four ticks. The digits 0 to 3
encode neutral, Left, Right and both. Other buttons remain released.
These are 256 branches per root with shared prefixes. The sampler
compares restored reference RAM with fresh power-on play.

```sh
nice ionice lake build
nice ionice uv run --no-project tools/fall_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 \
  /path/to/maru-rtarules.fm2 > /tmp/fall.txt
nice ionice lake env lean --run tools/fall-model.lean /tmp/fall.txt
```

Rows contain branch, tick, X relative to 3158 in 1/256 pixels,
packed velocity, absolute speed, moving left, Left masked, Y, player
state, collision bits 0 and 1, left and right speed limit bytes and
friction adder. Lean uses the observed table parameters, previous
mask and branch input to recompute velocity before contact. It checks
absolute speed, horizontal displacement and retained force on all
2,048 updates. Away from the wall it allows either a one-pixel push
with integer speed reset or unimpeded motion. Additional contact
constraints apply to the following counts.

| Root | Foot at X ≥ 3156 | Landing at X ≥ 3155 |
| --- | ---: | ---: |
| HappyLee | 704/768 | 224/256 |
| Maru | 664/768 | 190/256 |

All branches landed on tick four. Each root reached at most X = 3158.5,
or 3154.4375 with recorded speed at least 25. The checker rejected
three separate corruptions of HappyLee rows, changing X by one subpixel
at 0000 tick 1, force from 80 to 81 at 0000 tick 4 and absolute speed
from 2 to 25 at 0102 tick 4. The sweeps test two particular approaches.
They cannot establish that all reachable approaches satisfy the model.

## Ordinary slides

[Slide.no_improvement](../Speedrun/Slide.lean) covers grabs at Y < 162.
Here Mario can change sides immediately after the slide. Charging
the same two 24-tick waits as for the low grab would overstate the
minimum. Instead, the proof allows one tick for the first change,
24 more for the second, then the largest doubled acceleration and
even the running cap. Starting from rest below X = 3180, 45 ticks
cover at most 85 pixels. The door needs X ≥ 3267, so the dismount
and walk cost at least 71 ticks.

The flag starts at Y = 48. The score routine checks for Y ≥ 170
before adding 511 subpixels. Its first call is on the grab tick.
The player descends only while Y < 158, so cannot trigger early
release at Y ≥ 162. With any initial fractional byte the flag
takes at least 61 elapsed ticks to release. A byte below 61 forces
at least 62. The shorter interval is possible in the projection
with a starting byte of 61. Whether the ROM can reach that state
is separate.

Thus each ordinary slide costs at least 132 ticks through the door.
The Dash approach cannot reach the pre-snap X = 3158 before tick 234.
That costs at least 224 net ticks. Even 224 + 132 exceeds the 355
available. This argument needs no deep descent or rising hop.
It assumes normal flag dispatch, two side changes with the climb
timer, the second snap from rest and unobstructed travel to the door.

## Immediate grab window

[Window.timed](../Speedrun/PoleWindow.lean) derives the two timings
used in `TimedRise` for an uninterrupted jump from Y = 176. The
near-side check reaches the shaft at X = 3158–3161 and Y ≤ 167.
The right foot sits above the base throughout this X window.
Descending contact at Y = 160–164 lands at 160 before the side
probe. Deeper contact exits through the push routine. Hence a grab
at Y ≥ 162 must be rising. At X = 3160 or 3161 the head can also
cancel ascent from Y = 164 onwards.

Starting with zero vertical fraction, a fast jump reaches Y = 166
on tick two. It is already above the window on tick three. A slow
jump reaches Y = 164 on tick three and is above the window on tick
four. Lean allows any nonnegative gravity up to the class maximum
after the first tick, and uses monotonicity for all later rising
ticks. The reference uses the slow case with post-movement Y values
172, 168 + 32/256 and 164 + 176/256. The theorem needs continued
vertical movement without intervening collisions, the base and grab
motion bounds and ordinary geometry. Bounces, far-side grabs and
other launch heights remain open.

### Reproduce the checks

```sh
nice ionice lake build
nice ionice lake env lean --run tools/pole-window.lean > /tmp/pole-window.txt
nice ionice uv run --no-project tools/check_pole_window.py \
  'Super Mario Bros. (World).zip' < /tmp/pole-window.txt
nice ionice uv run --no-project tools/slide_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 \
  /path/to/maru-rtarules.fm2 > /tmp/slides.txt 2> /tmp/slides.log
nice ionice lake env lean --run tools/slide-check.lean /tmp/slides.txt
```

The py65 harness executes $dc64 with synthetic RAM for small Mario,
a fixed camera and the near-side block column. It checks X = 3152–3167,
Y = 144–191, all 256 vertical speed bytes at Y = 160–168 and ten
bytes at other heights. All 43,104 calls matched, including 6,528
grabs of which 2,048 were immediate. Suppressing the predicted
grab at (3158, 166) failed on speed byte 128. These local calls do
not establish that the input states occur in play.

For QuickNES the unit is a controller schedule from one of nine
forks per movie. Prefixes overlap. The sampler logs each schedule
and checks fresh RAM against restored play. Of 2,970 variants,
1,623 reached the 120-tick approach horizon. The rest included
1,345 ordinary grabs and two immediate ones. The two unmodified
calibrations also grabbed immediately. The checker accepted 220,123
rows across these 1,349 traces. Ordinary grabs all released at tick
62 and reached task 2 after 153–166 ticks. The checker compares
the flag, player and clock through release, then the side changes
and stride inequalities for ordinary slides. It adds back the
one-pixel door push to recover the final stride. The earlier model
missed the snap from Y = 161 to 160 in two trials. Restoring the
incorrect height in one trace caused rejection on tick one.
