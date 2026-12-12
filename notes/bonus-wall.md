# Alternative NTSC 1-1 bonus approaches

The [joint proof](normal-route.md) uses a tick-99 lower bound for
clearing the raised bricks at X = 173. The following Lean lemmas
derive the platform premises from earlier movement. They do not
prove that the listed cases exhaust all runs.

## First jump from the lower floor

[BonusWall](../Speedrun/BonusWall.lean) starts at first control with
Y = 48 + 104/256 and downward velocity 600/256. With gravity 40 and
the ROM's fractional speed clipping, reaching the lower floor takes
at least 34 ticks. This statement concerns the uninterrupted fall.

For a slow or medium first jump, call 11 is still low enough to meet
the right wall. Neither the raised bricks nor the floor allow a
landing before call 17. Lean checks both gravity rows for every
release time in the prefix. The assumed wall correction allows less
than half a pixel of overlap if integer speed has been stopped.
The byte friction model then gives X below 60 and packed velocity
at most 6399 by the end of call 17, at or after room tick 51.
This gives the starting bound for the platform acceleration proof.

[BonusSprint](../Speedrun/BonusSprint.lean) treats a fast first jump
after waiting on the floor. Count completed calls before launching.
For a launch by tick 40 with rightward speed at least 25, `RunIn`
requires X at least 37.0625. This follows by bounding the displacement
already spent building speed. The assumptions include a single
walking adder for positive speeds above the reset range during the
entrance fall, a single running adder on the first ground call and
at most doubled running gain later. Earlier leftward retreats are
allowed. The proof assumes ordinary integration when speed survives.

Keeping speed 25 through nine jump calls would add at least 14.0625
pixels, reaching X = 51.125. The wall is still in the way at call
nine for all 32 hold lengths. The speed must therefore drop. The
result also covers launches from tick 37 with zero integer speed
and a stale fast magnitude. Lean rules out landing before call 14
and bounds X below 60 then. For launches after tick 40 even full
speed after the ninth call leaves X below 65 at or after tick 55.

## Early contact on the left

The initial 3,608-schedule sweep falsified uninterrupted entrance
for seeds 78 and 314. Both landed at Y = 128 on tick 22. A sweep of
short leftward inputs found contacts on ticks 19 and 18 at Y = 112.
To reproduce the earliest from HappyLee post-frame 653, hold Left
for three calls, release for two, then hold Left for thirteen.
QuickNES lands at X = 13.9375, integer speed zero, recorded magnitude
19. Switching to B+Right reaches the lower floor on tick 49.

[BonusDetour](../Speedrun/BonusDetour.lean) proves tick 18 is the
earliest such foot landing given the entrance fall and a retreat
bound of 304 packed velocity units per call. The left foot must be
in column zero with a vertical offset below five. The model allows
X up to 15 after the push, with zero integer speed. It allows 456
units of acceleration on the first call, then 304 and a walking cap
while rebuilding speed. Another left-wall correction may return X
to 15. The checked windows vary with the landing height.

| Catch ticks | Calls charged at rebuilding speed | X ceiling after those calls |
| --- | ---: | ---: |
| 18–21 | 30 | 46.875 |
| 22–25 | 20 | 31.875 |
| 26–29 | 12 | 21.5625 |
| 30–33 | 6 | 16.9375 |

The table groups ticks conservatively. Some ticks cannot land.
Lean checks floor clearance for an ordinary unsupported fall and
two low-jump envelopes before the end of each window. Applying
`Rebuild` still requires the horizontal inequalities throughout that
window. Changes to the gravity or acceleration tables, repeated wall
landings and unusual collision paths require independent validation.
Even giving full running speed after each window leaves X below 65
at tick 55.

## Reproduction

Use the [QuickNES setup](../tools/README.md). Each generated input
schedule is a deterministic test. Shared starts and prefixes preclude
interpreting counts as independent evidence of universal coverage.

```sh
nice ionice uv run --no-project tools/bonus_wall.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 > /tmp/bonus-wall.txt
nice ionice uv run --no-project tools/bonus_exits.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 \
  /path/to/maru-rtarules.fm2 > /tmp/bonus-exits.csv
```

The revised wall check retains the two original failures as detours.
It exercises 3,251 low launches, 154 stale fast launches, 18 early
and 183 later rightward fast launches, and 278 left catches. All
3,884 cases passed the selected inequalities. The tick-18 catch and
the unchanged movie each matched fresh power-on RAM after restore.
The log gives schedule, class, start tick, hold, starting X in
subpixels, speed, magnitude, X after 9, 11, 14 and 17 calls and
check result. The generator specifies each mask sequence.

The exit check starts on the bricks on movement tick 77. Each root
supplies 1,014 variants. All 28,560 first-21-call checks across
1,360 low jumps respected the horizontal and vertical bounds.
Of 933 walk-offs, 387 reached the lower floor uninterrupted. The
earliest took 16 further calls. Interrupted falls are reported
separately. Of the 2,028 variants, 1,116 reached the side pipe
within the horizon. The earliest took 37 calls from the fork, against
34 for each reference. The CSV records individual post-call states.
