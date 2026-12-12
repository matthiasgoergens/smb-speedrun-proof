# The NTSC 4-2 warp to World 8

[FourTwo.lean](../Speedrun/FourTwo.lean) proves that the two movement
intervals together require at least **1,052 ticks** in this model.
The preceding bus requires at most 1,051. Thus the reference cost of
1,891 frames from the 4-2 intro load to 8-1 control is optimal for
these routes. The proof gives up to twelve ticks of improvement over
HappyLee's 588 + 476, all absorbed by the card.

The model covers two ways of building a camera offset followed by a
down pipe to the warp room and a fall past the end of its roof.
It also allows a late warp from the underground room as described
below, along with two projections of the [vine route](#the-vine).
Other camera manipulations, roof clips and changes to the load
sequence could fall outside these cases.
For background on the geometry, see the [warp tables and area
parser](https://github.com/mrwatts88/smb1-tas/blob/main/docs/warp-model.md).

## Could the underground warp go straight to World 8?

The [room checks](warp-gate.md#which-warps-can-change-the-world)
allow the invisible warp trigger to activate after the underground
text writes 5. The game stores this trigger in an enemy slot.
Activation increments the control byte to 6, which can select
World 8. We give the player any pipe position for this argument.
The text command is
in column 230, so the parser needs at least 3,328 pixels of scroll.
Assuming a page-zero start and net travel at the ordinary cap for
all but 40 of those pixels, this takes at least 1,316 ticks. Even
refunding the intermediate 48 + 27 transfer ticks charged in the
usual card calculation leaves 1,241 ticks. The preceding bus needs
at most 1,051. [FourTwo.lower](../Speedrun/FourTwo.lean) includes
this branch. Re-entry on a later page needs separate travel
accounting if the net distance assumption fails.

## Main room

A fast arrival at the pipe can lead to the wrong room. The camera
must stay far enough back to avoid parsing the next destination.
The model assumes the resulting slowdowns directly. It does not
derive them from a minimum camera offset.

[Offsets.lean](../Speedrun/Offsets.lean) counts lost displacement
relative to 640 subpixels per tick. Start at or behind X = 40 and
reach at least X = 1348. During the first 34 falling updates grant
packed speed 304 on the first tick and a gain of 152 per subsequent
tick. Immediately allow gains of 456 after that. Charge this envelope
only through tick 50. Over the final six ticks assume a braking
envelope ending at packed speed 4095, allowing 456 more per tick
backwards. The last update then gains less than one pixel. Those
conditions bound displacement, including any collision pushes.

In between, require one of these disjoint patterns at arbitrary times.

* In 19 ticks gain at most 17 pixels. Then spend 21 ticks recovering
  from speed at most 255 with at most 456 additional units per tick.
* Twice gain at most 2.5 pixels over two ticks and pay the same
  recovery envelope each time.

The opening costs 17,632 subpixels, either pattern costs at least
14,496 and braking costs 1,936. At 576 ticks even the upper bound
on final position falls 272 subpixels short. HappyLee satisfies the
first pattern starting on tick 200. Maru satisfies the second from
ticks 200 and 368.

## Warp room

[Roof.lean](../Speedrun/Roof.lean) reuses the first 32 steps of
`Dash` starting at X = 24. After that, grant full speed up to the
last ten ticks before reaching the gap at X = 957. Count backwards
from the speed at that crossing. Allow a walking clamp, a skid reset
below speed byte 11 and braking by 416 packed units per tick.

Assume X is still at least 957 eleven ticks after the crossing.
Over the twelve movements ending there, allow one net pixel of
rightward push beyond the velocity integral. Maru uses that pixel.
Backwards summation proves the velocity then cannot be below −2600.
At −2600 or below, even maximal preceding speeds would give at most
−336 subpixels over the twelve ticks before the push. The starting
point is left of X = 957.

For the first 28 updates after the crossing assume speeds decrease
by at most 416 per tick and stay at or above −6144. For the next
nine grant 456 per tick, then grant full speed all the way back.
The pipe needs X below 813. These are horizontal consequences assumed
for a particular fall and landing. The proof does not derive the
fall duration from vertical physics.

| Packed speed at crossing | Earliest crossing | Minimum return |
| --- | ---: | ---: |
| ≤ 2815 | 396 | 79 |
| 2816–3600 | 395 | 80 |
| 3601–4000 | 394 | 81 |
| 4001–4800 | 393 | 82 |
| 4801–5300 | 392 | 84 |
| ≥ 5301 | 390 | 85 |

The first row uses the clearance lemma. Faster entries use the speed
at the crossing directly. [RoofWitness](../Speedrun/RoofWitness.lean)
attains 475 ticks with crossing speed 2624. `FourTwo.tight` pairs
it with a 577-tick main room. These are synthetic movement paths.
Neither the collision geometry nor controller feasibility of the
witness is established.

## QuickNES checks

Use the [same NTSC files and core](../tools/README.md) as the other
route checks. The first command records the individual observations.

```sh
nice ionice -c 3 uv run --no-project tools/check_roof.py \
  "$core" "$rom" "$happy" "$maru" /tmp/roof-open.txt > /tmp/roof.txt
nice ionice -c 3 lake env lean --run tools/dash.lean --roof /tmp/roof-open.txt
nice ionice -c 3 lake build --quiet
```

Compare a restored unedited replay with power-on in each room.
For each movie and room use seeds 0–63 to replace one to four
controller inputs. In the main room split seeds 16/16/32 across
ticks 190–226, 360–390 and 565–587. Require a down pipe followed
75 ticks later by World 4 control at X = 24 by tick 700. In the
warp room edit ticks 371–427 and check World 8 pipe entries by
tick 530. Successful exits must satisfy every projected bound.
The samples share prefixes and do not measure a success probability.

| Movie | Main exits / trials | Warp exits / trials | Uncovered exits |
| --- | ---: | ---: | ---: |
| HappyLee | 10/65 | 20/65 | 0 |
| Maru | 19/65 | 10/65 | 0 |

The remaining 101 main and 100 warp trials missed the respective
criteria. Lean checked both unedited openings, 64 updates in total.
On HappyLee's recorded positions, adding 16 subpixels at main tick
588 violates the braking check. Subtracting one subpixel at warp
tick 407 violates clearance. Both synthetic changes were rejected.

## The vine

[Vine.lean](../Speedrun/Vine.lean) measures from underground control
to entry into the World 8 pipe. We refund all 75 ticks of the
intermediate pipe and entrance already in the split record, so the
previous bus allows **1,126 ticks**. Both arguments use disjoint
intervals. They grant a pixel of initial vine height and any starting
phase. Growth can advance on phases 2 and 3 of each four-tick cycle.
The credit function `min(phase, 4 − phase)` gives a lower bound of
2h − 4 ticks to reach height h, including pauses.

* With a roof crossing, reaching the vine block from X = 40 takes
  at least 391 ticks even at full speed. Allow eight pixels for the
  head probe. The two vines need 60 and 188 ticks to reach heights
  32 and 96. Climbing from Y = 240 to 152 needs 100 ticks even
  granting a pixel of fraction. From X ≤ 80 to X ≥ 957 and back to
  X ≤ 812 costs 351 + 58 ticks. Even granting free underground ascent
  and room transfer, **1,148 ticks** imply at least **1,912 frames**
  from intro load to 8-1 control, one bus behind the reference.
* Even direct access to the pipe at X ≥ 804 costs 290 ticks after
  release. Here assume the ordinary opening fall for 50 ticks, so the
  approach costs 418. The first climb starts at 8 ≤ Y < 32 and ends
  at Y ≤ −29. The written row at (96 − h) div 16 must match the
  lower probe at (Y + 24) div 16. Starting higher saves climbing time
  but takes more growth. Together they cost at least 122 ticks. Add
  24 ticks for common loading tasks and the same 188 + 100 ticks upstairs.
  **1,142 ticks** exclude the earlier bus but allow a tie.

### Code and replay checks

After `lake build`, run the following with the [replay
inputs](../tools/README.md) and the World NTSC ROM.

```sh
nice ionice -c 3 uv run --no-project tools/check_vine.py CORE ROM HAPPY.fm2
```

The checker generates a temporary Lean file from four PRG slices.
It checks the growth update at `$B95B` for every frame-counter byte
including wraparound, the height gates at `$B999` and `$B0AC`, and the
vertical update at `$B3CF`. With speed bytes `$FF` and `$20` and no
underflow, the latter subtracts exactly 224 subpixels, including
carries across the fraction and both position bytes. This uses
the local instruction semantics in [Selector](../Speedrun/Selector.lean).
The proof assumes the call sites, frequency, speed setup, initial
heights, geometry, probe selection and transfer sequence. It does
not exclude corruption or an alternative entrance.

The controller test follows HappyLee through the block hit at tick
455, builds steps, grabs the vine and waits 0 through 15 ticks before
pressing Up. It reuses part of the roof input with a speed correction
at roof tick 153. With zero wait the selected row first contained
`$26` at tick 521. Automatic ascent began at tick 715 at Y = 31.
Spawn, full growth, top and release occurred at 811, 1,002, 1,102
and 1,127. Mario went from X = 75 to 958 and entered the pipe at
X = 812 on tick 1,593. Each wait shifted ascent and every subsequent
milestone by exactly that wait. All 16 schedules reached World 8.
These are variations of one route. They exercise both sets of
inequalities and give no evidence that direct access is feasible.
