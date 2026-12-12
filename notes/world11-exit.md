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
