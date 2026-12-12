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
