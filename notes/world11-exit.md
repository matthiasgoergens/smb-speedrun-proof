# World 1-1 exit deadline

The deterministic replay comparison asks when the six-count star-flag
timer is armed, when it expires and when the level byte changes. Frames
are one-based QuickNES ticks under the two-neutral-row alignment in
[the replay instructions](../tools/README.md). Boot alignment, lag,
pause, timer freezes and music can affect the comparison. The practical
difference is one tick at timer arming, which can save 21 at the exit.

| Replay | Arms timer | Phase at arm | Expires | World 1-2 |
| --- | ---: | ---: | ---: | ---: |
| HappyLee NTSC | 1815 | 20 | 1941 | 1942 |
| Maru NTSC | 1819 | 16 | 1941 | 1942 |

Both runs arm slot 0 at star-flag task 4. From arming to the load,
each successive trace row decrements the clock phase or rolls it from 0
to 20. The slot timer decrements only at rollover. Music, pause bit 0
and timer control are zero throughout the interval. Task 5 first
appears on expiry and the level byte changes on the next tick.

The relevant ROM paths are `DecTimers` at $80f6,
`DrawFlagSetTimer` at $d396, `DelayToAreaEnd` at $d3a2 and
`RdyNextA` at $b2f6. The
[annotated disassembly](https://www.6502disassembly.com/nes-smb/SuperMarioBros.html)
shows the timer writes and music gate. The prior
[timing model](https://github.com/mrwatts88/smb1-tas/blob/f64848d9a9419161930ef735e66d3024da7722ac/docs/timing-model.md)
also derives the expiry and one-tick hand-off.

Lean checks the countdown recurrence and the arithmetic for the
observed grid. For an arm frame `a` and phase `p`, the expiry is
`a + p + 106` with the interval clock continuously enabled. The
earliest normal load is the tick after expiry. On the observed grid
`(a + p) % 21 = 8`, an exit before 1942 requires arming by **1814**.
This implication still applies if music or a clock stall after arming
delays the load. Extending it to alternative executions requires
proving which can shift the grid before arming and which can bypass
the star-flag task sequence.

## Europe Rev A

The PAL replay arms on FCEUmm frame 1500 at phase 4, expires on 1595,
and enters 1-2 on 1596. The phase reload is 17, giving an 18-tick
period. The same clock instruction sequence at CPU address $8102 in
both supplied ROMs loads immediate 17 in Europe and 20 in World.
Every phase and slot-0 countdown from arming through the load matched
the PAL recurrence. The 18-tick grid has `(arm + phase) % 18 = 10`,
so the deadline to arm one bucket earlier is **1486**.

The `FlagExit` projection allows arbitrary choices of whether timers
run, game logic runs, and the music wait clears on each post-arm tick.
`early_arm_of_earlier_pal_load` proves the early-arm requirement for
all paths in that projection. Reaching it from an unarmed state and
justifying the phase grid under arbitrary pre-arm play remain separate
proof obligations.

## Generated play

The experimental unit was a generated input suffix from a fixed 1-1
replay state. For each ROM, seeds 0–11 supplied 500 ticks from the
movement root and 220 ticks from the flag root. Held masks include
neutral, forward and randomly chosen button combinations. Controller 2
is neutral. The compare used executable Lean transition values and
counted only observations after the fork. Match means exact byte
agreement. Rollover, pause, timer freeze and the armed timer provide
coverage checks. Rows outside the 1-1 engine scope are excluded.

```sh
nice ionice lake env lean --run tools/clock-model.lean > /tmp/smb-clock-model.csv
nice ionice uv run --no-project tools/check_clock.py --model /tmp/smb-clock-model.csv \
  --region PAL --movement-prefix 175 --flag-prefix 1496 \
  --core /path/to/fceumm_libretro.so --rom 'Super Mario Bros. (Europe).zip' \
  --movie /path/to/happylee-supermariobros-europe-warps.fm2
nice ionice uv run --no-project tools/check_clock.py --model /tmp/smb-clock-model.csv \
  --region NTSC --input-skip 2 --movement-prefix 200 --flag-prefix 1811 \
  --core /path/to/quicknes_libretro.so --rom 'Super Mario Bros. (World).zip' \
  --movie /path/to/happylee-supermariobros,warped.fm2
```

| Region | Enabled ticks | Rollovers | Paused | Frozen | Armed slot checks |
| --- | ---: | ---: | ---: | ---: | ---: |
| PAL | 3660 | 206 | 4161 | 219 | 1702 |
| NTSC | 3901 | 186 | 4412 | 163 | 2138 |

Rollovers are included in enabled ticks. Armed slot checks overlap the
three tick types. Both passed without a mismatch. The negative control
adds `--model-reload 20` to the PAL command. It fails on movement seed 0,
frame 274, where the ROM reloads from 0 to 17. The outcomes are
differential evidence for the interval clock. The runs do not cover
all reachable states, and the frame sampling is conditioned on the
engine and frame counter.

## Different routes can have different phases

[RouteClock.lean](../Speedrun/RouteClock.lean) starts from QuickNES
post-frame 194 with phase 1. Count enabled updates until arming as
`active`, and the other elapsed ticks as `stalls`. A normal clock
update preserves (active + phase) mod 21 = 1. A stall changes neither
quantity. After arming, even the fastest normal exit costs phase + 107.
Thus the load frame is at least 194 + active + stalls + phase + 107.
The latest possible active count for a load before 1942 is 1639,
or 1618 if at least two stalls are required. This permits extra lag
before and after arming provided the charged work uses enabled ticks.

This distinction changes the [surface argument](surface-bound.md).
That route can avoid the two observed pipe-load stalls and potentially
arm at 1833. The stronger opening acceleration proof rules it out under
the surface assumptions.

### Joint budget for the pipe route

Use movement lengths from the first engine-8 frame in each room to the
exit frame. The stage timer runs on the former and skips the latter.
It starts at 401 and each room starts with a cleared wait counter.
The first check costs one display unit, and subsequent decrements are
at least 24 updates apart within that room. Lean proves that a room of
length n can consume at most ceil(n / 24) display units. Define its
net cost as n minus that quantity. This cost is nondecreasing.

| QuickNES segment | HappyLee | Maru |
| --- | ---: | ---: |
| Opening movement | 368 | 370 |
| Descent and bonus entrance | 91 | 91 |
| Bonus movement | 111 | 111 |
| Side entry and surface return | 282 | 282 |
| Final movement through pole grab | 240 | 243 |
| Stage timer at pole | 370 | 369 |
| Pole to conversion task | 126 | 126 |
| Conversion through arm | 403 | 402 |
| Armed phase | 20 | 16 |
| Load | 1942 | 1942 |

The timing model assumes two transfer costs of at least 90 and 281
enabled ticks and at least two stalls overall. The traces show one
stall per load, two frames after the area change timer reaches zero.
The vertical entry timer starts at 48, the side timer at 160.
After conversion the ordinary sequence costs one zero check and
32 raise ticks. These assumptions exclude timer corruption, alternate
transfers and bypasses. The model also assumes the active ticks pay
for the movement, slide, walk and countdown. A freeze that allows
progress while the interval clock is stopped needs separate treatment.

Subtract the transfers, 401 starting units and 33 flag ticks from
1618. The combined net cost of all three rooms plus the slide and
castle walk must be at most **813** for an improvement. The
[opening proof](dash.md) charges at least 352. This leaves **461**
for the bonus room, final room and castle sequence together.
If bonus movement takes at least 111 ticks and the castle sequence
at least 126, the last room must take at most 239 ticks. With a
first room slower than 368 the limit tightens to 238. These are
conditional bounds. Shorter castle sequences remain candidates.

[RouteWitness.lean](../Speedrun/RouteWitness.lean) checks the
reference timing and a sensitivity case. A hypothetical 239-tick
final room with unchanged 126-tick walk loads at 1921 in the timing
model. No controller sequence has been established for that case.

### Delay experiment

For each reference, insert 1 through 24 neutral frames immediately
after the start of each movement room, one change per replay.
Keep the remaining inputs unchanged. Check the prefix, display
cadence, transfer lengths, phase recurrence and load timing through
frame 2400 or the end of the ordinary route. A single tick matters.
Each emitted JSON line records an individual attempt including
partial results and departures from the expected engine states.

```sh
nice ionice uv run --no-project tools/check_route_clock.py \
  --core /path/to/quicknes_libretro.so --rom 'Super Mario Bros. (World).zip' \
  --happylee /path/to/happylee-supermariobros,warped.fm2 \
  --maru /path/to/maru-rtarules.fm2 > /tmp/route-clock.jsonl
```

Of 144 variants, 90 loaded on frame 1942, 30 on 1963 and 24 did
not complete the measured route. All 384 completed movement legs and
264 transfers matched. Every completed variant had a 126-tick castle
sequence. The HappyLee bonus fork still loads on 1942 with 21 extra
neutral frames because the stage timer drops from 370 to 369. At
22 extra frames the load moves to 1963. The experiment tests timing
laws on the observed paths and does not establish universal coverage.

The [castle analysis](castle.md) extends the target to last-room
lengths 240 and 241 when the retained horizontal history allows a
125-tick walk. The 126-tick value in the delay experiment cannot be
assumed for all grabs.
