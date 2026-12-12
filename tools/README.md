# TAS replay

Use a local copy of the NTSC world ROM and the FM2 from
[HappyLee’s TASVideos publication](https://tasvideos.org/1715M). The movie
inside the download has SHA-256
`66f28af696f95f642ae962829d51a4d7071ee3255cf39b277c84c6f3ff6e191b`.

Build [QuickNES](https://github.com/libretro/QuickNES_Core) at commit
`26bb785c9deddb66a17717b21bb4e328f03ade32` with `nice ionice make -j4` in its
checkout. Run the harness from this repository.

```sh
nice ionice uv run --no-project tools/replay.py \
  --core /path/to/quicknes_libretro.so \
  --rom 'Super Mario Bros. (World).zip' \
  --movie /path/to/happylee-supermariobros,warped.fm2 \
  --input-skip 2 > replay.csv
```

The harness reads the ROM checksum from the movie and passes both
controllers to the core once per emulator frame. It enables simultaneous
opposite directions in QuickNES. RAM is sampled after the frame. Both
output indices are one-based. With the two neutral input rows skipped,
the FCEUX trace row is the QuickNES emulator frame plus 3, or the
movie input row plus 1.

| Event | QuickNES frame | Movie input row | FCEUX trace row |
| --- | ---: | ---: | ---: |
| First `mode=1, world=0, level=1` | 1942 | 1944 | 1945 |
| First `mode=2` | 17865 | 17867 | 17868 |

The 11 RAM fields agree for 17,864 of 17,866 aligned rows against the
[archived FCEUX trace](https://github.com/mrwatts88/smb1-tas/blob/f64848d9a9419161930ef735e66d3024da7722ac/data/wr/fceux_wr.csv).
The two differing rows are the first two QuickNES frames. FCEUmm at
`fb919fb6fa881aaa6279b765d480220579e5c606` desynchronised during 1-1 with
the same harness when tested with zero or one neutral row skipped.

The same command with
[Maru’s RTA-rules movie](https://github.com/mrwatts88/smb1-tas/blob/f64848d9a9419161930ef735e66d3024da7722ac/data/wr/maru-rtarules.fm2)
(`270f0c3ddcbedd110fb1eb76b23eccfa80a5e4f07183eb35efdeed250599c2cd`)
also reaches World 1-2 on QuickNES frame 1942. Its first 1,944 movie rows
contain zero opposing-direction inputs and one Start on row 42. The game
frame byte at the transition is 246, compared with 248 for HappyLee. The
first `mode=2` is at QuickNES frame 17879.

The harness accepts a reset marker in the first FM2 row as part of the
power-on alignment convention. It starts the core once and does not
issue an additional reset. It rejects later reset commands.

The first sampled bonus-pipe state (`mode=1, world=0, level=0,
engine_subroutine=3`) is on QuickNES frame 562 for HappyLee and 564 for
Maru. Thus the routes tie at the level split even with different pipe
entry frames.

## Full-game timing control

The prior investigation's
[N1 candidate](https://github.com/mrwatts88/smb1-tas/blob/f64848d9a9419161930ef735e66d3024da7722ac/data/candidates/smb1-warps-n1-17846.fm2)
tests the distinction between final input and axe contact. Replay it
with the same ROM, core and alignment and append `--coast 180` to let
the game run after the movie. In QuickNES the candidate reached the
axe on frame 17866 with its last non-neutral input on movie row 17846.
HappyLee reached the axe on frame 17865 with the last non-neutral
input on row 17849. These are one-based indices.

As a control, `--frames 17847 --coast 180` kept HappyLee's last input
and reached the same axe frame. Repeating with `--frames 17846`
failed to reach the axe during the coast. N1 likewise failed during
the coast with `--frames 17843`, which cuts off its last input.
The `--frames` count is after the two skipped neutral rows.

This independently reproduces the prior investigation's three-input-row
gain and one-frame axe loss. The result is faster under last-input
timing and slower under axe timing. The decision whether it obsoletes
the publication depends on the category's timing convention.
[Prior investigation](https://github.com/mrwatts88/smb1-tas/blob/f64848d9a9419161930ef735e66d3024da7722ac/docs/experiments/N1-bowser-reroll.md)

## Europe Rev A replay

Use the input movie from [the PAL publication](https://tasvideos.org/6622M)
(SHA-256 `0ab92da7140648baed257fd7cb0f8c61fb12d0384315d2d0ddc3dd60d8f483c9`).
The supplied Europe ZIP matches the movie's PRG+CHR MD5
`ba39dde63ab209b1bc751e0535e72b18`. The archive and ROM stay untracked.

Build [FCEUmm](https://github.com/libretro/libretro-fceumm) at
`fb919fb6fa881aaa6279b765d480220579e5c606` using `nice ionice make -j4`.
Use native PAL and no skipped input rows.

```sh
nice ionice uv run --no-project tools/replay.py \
  --core /path/to/fceumm_libretro.so --region PAL \
  --rom 'Super Mario Bros. (Europe).zip' \
  --movie /path/to/happylee-supermariobros-europe-warps.fm2 > pal.csv
```

Two independent FCEUmm processes gave identical traces. The first
World 1-2 row was 1596 and the first `mode=2` row was 14759. These
are one-based FCEUmm frames. The FM2 has 14760 rows. The core
allows both opposite-direction pairs in this TAS replay.
