# NTSC World 1-1 surface route

From the observed opening controllable state on QuickNES frame 194 at
x = 40, allow full speed of 2.5 pixels per frame immediately. Reaching
the flagpole probe at x = 3158 then needs at least 1248 ticks. Give the
surface route zero cost for the flag slide and castle walk. Charge only
the remaining units of the displayed countdown and 32 flag-raise
ticks. Even this optimistic route cannot arm the timer before
**frame 1822**, past the [earlier bus deadline of 1814](world11-exit.md).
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
