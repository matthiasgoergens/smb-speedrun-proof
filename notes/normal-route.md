# A conditional optimum for NTSC World 1-1

[`Speedrun.World11.normal_optimal`](../Speedrun/NormalRoute.lean)
constructs a route loading 1-2 on QuickNES frame 1942 and proves that
every `NormalRoute` loads on or after that frame. Lean checks both
parts using the standard axioms. This is a theorem about a projection
of gameplay. There is no proof yet that arbitrary inputs to the ROM
must satisfy one of its cases.

The [clock argument](world11-exit.md) counts enabled updates separately
from lag. The [surface case](surface-bound.md) charges no walk at all.
The pipe case uses the [ordinary transfer model](transfer.md)
to charge two missed updates and assumes the ordinary countdown.
An earlier load would require net room costs plus walk of at most 813.
The immediate grab gives 352 + 106 + 230 + 126 = 814. A
[higher grab](castle.md#ordinary-slides) gives at least
352 + 106 + 224 + 132 = 814 even with a relaxed walk. Net cost subtracts up to
one stage timer unit per 24 ticks, rounding up separately in each room.

| Movement segment | Minimum ticks | Key restriction |
| --- | ---: | --- |
| [Opening](dash.md) | 368 | Early acceleration and pipe window |
| [Bonus](../Speedrun/Bonus.lean) | 111 | Platform approach and covered exits |
| [Return](../Speedrun/Return.lean) | 240 | Run-up and rising grab after a deep fall |
| [Castle](castle.md) | 126 | Ordinary dismount after that grab |

## Underground

The front wall starts at X = 64. The right side probe adds 13.
One sufficient approach has a tick at or after 45 with X below 51
followed by six ticks gaining at most 1.5 pixels each, ending at packed
velocity at most 6399. From there it uses the post-landing part of
`Dash.Step`, including the cost of changing facing. Even with the
earliest start the X ceiling on tick 98 is strictly below 172.6875.
To clear the last brick at X = 175 the left foot at X + 3 needs
X at least 173. This takes until at least tick 99. The same deadline
holds with just the running cap from any tick at or after 55 with
X below 65. [First jump and wall checks](bonus-wall.md) explain how
different approaches satisfy these inequalities.

The final jump starts on the bricks at Y = 128. The fast class
begins with vertical velocity −1280 in 1/256 pixels. Lean checks all
1 to 32 initial low-gravity calls. At first return to launch height
the downward speed is exactly 1024 and overshoot is less than four
pixels. Reaching Y = 176 therefore takes another 12 ticks. This
argument assumes the first crossing already clears the bricks and
the trajectory continues to the lower floor without interruption.
The [exit extensions](../Speedrun/BonusExits.lean) cover low jumps
and walking off. Low jumps use the walking table even when friction
is doubled. At least 21 calls cost one pixel each against the running
cap, giving at least 112 ticks from room start to the side pipe under
the wall and ordinary jump assumptions. Walking off at Y = 128 with
zero vertical velocity needs at least 14 further calls to reach the
floor even allowing 144 units of gravity and no speed clipping. This
gives at least 113 ticks. Head impacts, intermediate landings and
ways through the bricks still need coverage.

The proof has no coin quota. The pinned
[smb-opt case](https://github.com/MrWint/smb-opt/blob/daa44287bc9ccab7e85b430e80bf7dff77542542/src/case/w11.rs)
has coin-count filters in `W11SubSidePipeEntry`. A dry search with
those filters would leave lower-coin routes open.

## Returning to the surface

The pipe puts Mario at X = 2616. Translate the [opening](dash.md)
origin to this position. With the same acceleration inequalities and
running cap, tick 232 reaches at most X = 3154.1875. If landing by
236 involves three deep foot checks, the first happens by 233. Even
2.5 pixels of motion followed by the one-pixel correction leaves X
below 3156. Thus at most two checks can end inside the foot column.
The [contact proof](castle.md) then forces X below 3158 on landing
and after any modelled waits. The three-tick rising grab requires
X at least 3158 at launch. The two-tick alternative is impossible
even with a later landing. Hence the earliest covered grab is 240.

The [gravity and late contact proofs](descent.md) cover slower
descents, repeated jumps and landings on the pole base. Even without
a limit on the number of foot checks, a faster ordinary exit needs
deep contacts on all four ticks from 234 to 237. The vertical
projection excludes that sequence.

The theorem allows varying approaches and floor delays. It also
covers ordinary slides starting above the instant release threshold.
Its scope excludes castle skips and changes to the assumed
geometry. A different route could also change transfer timing, bypass
a checkpoint or arrive at 1-2 with a better state for later levels.

## Differential checks

Use the [QuickNES setup](../tools/README.md) and World ROM. Times
are measured after the two-row alignment. These are deterministic
transition comparisons, with overlapping prefixes between cases.

```sh
nice ionice lake build
nice ionice lake env lean --run tools/bonus-model.lean > /tmp/bonus-model.txt
nice ionice uv run --no-project tools/check_bonus.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 /tmp/bonus-model.txt > /tmp/bonus.txt
nice ionice uv run --no-project tools/return_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 \
  /path/to/maru-rtarules.fm2 > /tmp/return.txt
nice ionice lake env lean --run tools/return-check.lean /tmp/return.txt
```

The bonus checker compares the entrance fall, the HappyLee horizontal
witness on ticks 34–99 and the jump from tick 78 through side entry
at 111.
At the same root it varies A hold from 1 through 32 with neutral, Left and
B+Right. All 4,425 vertical updates through first landing agreed,
including the reference. Of 96 variants, 27 landed on the lower
floor. All cleared X = 173 at crossing and landed 12 calls later.
Other landings cut the trajectory short. Changing the first modelled
jump position by one subpixel caused the checker to fail.

The return checker compares both reference runs up to Y = 161,
including all 234 projected HappyLee witness rows. From each root
it tests holds, turns, jumps, seeds 0–127 and edits to individual
movie rows. The generated cases end at 252 ticks, departure from
the engine state or the run-up cutoff. Boundary rows are included.
All 188,157 steps across 1,501 cases passed. Of the generated
cases, 97 reached the cutoff, 276 reached the horizon and 1,126
entered engine 11. The [contact checks](castle.md) cover the next
four calls from the two reference states.
