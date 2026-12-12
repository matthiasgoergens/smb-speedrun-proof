# Controller polls in the NTSC release

QuickNES observed at most one controller latch in each emulator frame of
HappyLee’s published warps movie and one generated input trace. The relevant
SMB3 game-end runs rely on its routine polling again when successive readings
differ. The annotated SMB1 disassembly shows a single fixed pass through
both ports under the normal NMI handler. It calls `ReadJoypads` once,
toggles the strobe once, and reads eight bits from each port. See the
[SMB3 submission discussion](https://tasvideos.org/Forum/Topics/21217?CurrentPage=4&Highlight=487479&PageSize=25&Sort=CreateTimestamp)
and [SMB1 input disassembly notes](https://github.com/mrwatts88/smb1-tas/blob/f64848d9a9419161930ef735e66d3024da7722ac/docs/input-semantics.md).

The experimental unit is one `retro_run` in a fresh power-on movie replay.
The measurement counts controller I/O calls in the core, with a falling
edge on bit 0 of a write to $4016 counting as a latch. Two or more latches
in one frame would provide a timing window in this model for separately
latched button bytes. A zero-access count refers to QuickNES controller
I/O and its own frame boundaries. The samples are correlated within each trace and
support only coverage of these replays. QuickNES documents that it omits
transparent-latch behaviour while the strobe is high. These measurements
do not establish a hardware or all-input bound.

| Trace | Frame count | No accesses | Exactly one latch with eight reads per port | Other |
| --- | ---: | ---: | ---: | ---: |
| HappyLee warps movie | 17,866 | 22 | 17,844 | 0 |
| Generated input after World 1-1 starts | 17,866 | 6 | 17,860 | 0 |

Each single-latch frame had two writes, one rise, one fall and zero reads
while the strobe was high. Both traces had bit-for-bit equality on all
emitted RAM fields in replay against the unmodified core. The generated
trace stays in 1-1 and spends 8,831 frames paused in engine subroutine 8.
The 22 zero-access frames on the published replay are emulator frames
1, 2, 3, 5, 6, 42, 612, 926, 1944, 2443, 3814, 6042, 6541, 7220, 7771, 10813,
12956, 15057, 15795, 16232, 16597 and 17467. The generated trace has
zero accesses only on the first six frames of that list.

## Reproduction

Build a separate checkout of QuickNES commit
`26bb785c9deddb66a17717b21bb4e328f03ade32` after applying
[`tools/quicknes-polls.patch`](../tools/quicknes-polls.patch). The patch
exports six counters and resets them before stepping each emulated frame.
Run the [ordinary replay](../tools/README.md) against the instrumented
core with `--polls` to print the six counters after the RAM columns.
Keep `--input-skip 2` for the two SMB movies. Drop the six added columns
and compare each row with the replay from the unmodified core.

For the generated movie, run this Python snippet with the path to the
published FM2 as its argument. Its output goes to standard output.

```python
from pathlib import Path
import random
import sys

rows = Path(sys.argv[1]).read_text().splitlines()
first_input = next(i for i, row in enumerate(rows) if row.startswith("|"))
prefix = rows[:first_input + 196]
rng = random.Random(0)

def pad():
    bits = rng.getrandbits(8)
    return "".join(
        button if bits & (1 << i) else "." for i, button in enumerate("RLDUTSBA")
    )

for _ in range(len(prefix), len(rows)):
    prefix.append(f"|0|{pad()}|{pad()}||")
print("\n".join(prefix))
```

The generated movie’s SHA-256 is
`da115dc20e12d61432851fca302673e6fb81e68a9d0849ff53e8f4f7d99e8aff`.
Summarise the last six columns with a histogram over ordered tuples,
keeping rows with zero counts. In the original runs, the published and
generated CSV SHA-256 digests were respectively
`962d76232c5780c61a46cd1fffd802b2c3b6e5700be2190958e177c8e0b743f4`
and `c413d9ae6bc99e5fac0cabe121fdcacf4e45a36a9f6a5210abc74580f2f24e45`.

The positive control is an original NROM program whose main loop raises
the strobe, reads $4016, lowers the strobe, reads $4016 and $4017, then
repeats. Assemble it from the bytes below and replay the generated movie
with `--polls` and the default `--input-skip 0`. All ten frames in the
control produced 2,206 writes, 1,103 rises, 1,103 falls, 2,206 reads of
$4016, 1,103 reads of $4017 and 1,103 high-strobe reads.

```python
import base64
import hashlib
from pathlib import Path

program = bytes.fromhex("a9 01 8d 16 40 ad 16 40 a9 00 8d 16 40 ad 16 40 ad 17 40 4c 00 80")
prg = bytearray(16384)
prg[:len(program)] = program
prg[-4:-2] = b"\x00\x80"
payload = prg + bytes(8192)
Path("/tmp/poll-control.nes").write_bytes(b"NES\x1a\x01\x01" + bytes(10) + payload)
md5 = base64.b64encode(hashlib.md5(payload).digest()).decode("ascii")
Path("/tmp/poll-control.fm2").write_text(
    f"version 3\nport0 1\nport1 1\nromChecksum base64:{md5}\n"
    + "|0|........|........||\n" * 10
)
```

## Stock accessories and proof scope

I checked the supplied World and Europe ROM payloads. Both have the
controller strobe stores at CPU addresses `$8e5e` and `$8e63` and
the indexed port load at `$8e6d`. Both have the NMI vector `$8082`.
These are byte-pattern observations against the two ROMs. Other
addressing modes and unusual code paths require a reachability proof.
[Annotated disassembly](https://www.6502disassembly.com/nes-smb/SuperMarioBros.html)

* **Four Score and NES Satellite.** Each port's first eight reads
  carry the primary controller. The additional pad and signature follow.
  `readAdapterPort_eq` proves that a clean eight-read SMB1 poll discards
  those later bytes. A Famicom adapter on D1 can also contribute a
  primary mask on that line.
  [Adapter protocols](https://www.nesdev.org/wiki/Four_player_adapters)
* **Zapper and Famicom microphone.** The gun drives D3 and D4, and
  the microphone drives D2. The poll combines D0 and D1 and discards
  the other data bits. `portButton_eq_of_low_lines` permits arbitrary
  values on those other bits.
  [Controller port registers](https://www.nesdev.org/wiki/Controller_port_registers)
  [Zapper wiring](https://www.nesdev.org/wiki/Zapper)
* **Famicom expansion pads.** The normal poll ORs an expansion-pad bit
  on D1 with the primary-pad bit on D0. That can offer a different
  physical way to enter the same mask, including opposing directions.
  The all-masks search alphabet already includes those values. The
  human Any% rules have additional controller restrictions.
  [Controller port registers](https://www.nesdev.org/wiki/Controller_port_registers)
  [Speedrun.com rules](https://www.speedrun.com/smb1?rules=game)

These reductions cover the documented data lines and clean strobe
protocol. The accessory result is from protocol analysis and Lean.
The QuickNES experiment used ordinary controllers. The model still
needs to establish that all allowed cartridge executions preserve
these polling assumptions, including clock effects and whether
unusual execution can reach other code paths.

## Arbitrary code execution

SMB3's 13-frame run uses an input retry loop and reaches an unintended
hardware interrupt path. The SMB1 cartridge's normal poll has no
matching-input retry. `subframe_poll_step_iff` reduces an arbitrary
input waveform to one pair of masks given a single clean poll and a
game update that sees only its filtered results.
[SMB3 submission](https://tasvideos.org/7273S)

SMB1's published cartridge ACE demonstration starts from a savestate
that reproduces a cartridge swap from SMB3. The published FDS ACE
run starts from power-on, uses the FDS Minus World and operates on the
disk system's different hardware. Both are TASVideos Alternative
publications. The inspected sources contain no demonstrated ACE
run from a cold boot using only the stock SMB1 cartridge. That is a
search result, not a claim of impossibility.
[Cartridge demonstration](https://tasvideos.org/8991S)
[FDS demonstration](https://tasvideos.org/7167M)

## Code-level accessory check

`rom_eight_reads_congr` proves the result directly for the projected
ROM loop. It starts Y at eight, reads one byte per iteration and rotates
the OR of D0 and D1 into the accumulator. The loop branch uses the
decremented Y, so the raw byte cannot influence the read count. For
all bus traces that agree on D0 and D1 on those reads, the saved
accumulator agrees. Applying the same Start/Select filter to equal
bytes and prior masks also agrees.

The loop stores the raw byte in zero-page scratch `$00`. This byte
can differ at return even when the decoded inputs agree. In the
normal NMI continuation, neither the pause routine nor the top-score
routine reads that scratch byte. The countdown code then reaches the
random generator's store at `$8124`, overwriting it before the main
game update. The byte-range check anchors the inspected code in both
supplied ROMs, including the two called routines and the difference
in interval reload. This is source inspection plus a proof of the
projected loop, with a full CPU and interrupt refinement still open.
[Annotated disassembly](https://www.6502disassembly.com/nes-smb/SuperMarioBros.html)

```sh
nice ionice uv run --no-project tools/check_poll_rom.py --region NTSC \
  'Super Mario Bros. (World).zip'
nice ionice uv run --no-project tools/check_poll_rom.py --region PAL \
  'Super Mario Bros. (Europe).zip'
```

## FCEUmm accessory trial

The experimental unit is one full replay with each device configuration,
compared with a standard-pad baseline under FCEUmm at the
[PAL replay revision](../tools/README.md#europe-rev-a-replay). The
comparison detects any changed byte in the emitted RAM projection.
Boot alignment and core device configuration are held fixed. The
published input keeps port 2 neutral. A second sequence starts from
power-on, sends Start after 60 neutral rows, and then generates its
remaining 900 inputs using seed 65. It uses no TAS inputs. For each
sequence, the Four Score's extra pads vary with seed 64 and the
Zapper cycles through aim positions and trigger states.

```sh
nice ionice uv run --no-project tools/check_accessories.py \
  --core /path/to/fceumm_libretro.so --rom 'Super Mario Bros. (Europe).zip' \
  --movie /path/to/happylee-supermariobros-europe-warps.fm2
```

| Primary input | Four Score rows agreeing | Zapper rows agreeing | Game engine rows in each |
| --- | ---: | ---: | ---: |
| Published PAL movie | 14,760 of 14,760 | 14,760 of 14,760 | 13,358 |
| Independently generated from power-on | 961 of 961 | 961 of 961 | 756 |

The original test program checks that the emulator actually applies the
configuration. On each port's ninth read, D0 changed from 0 with both
extra pads neutral to 1 with both A buttons pressed. The trigger test
observed both values of D4 on the Zapper port. These emulator trials
cover the configurations and inputs above. The proof quantifies over
all raw byte values for the normal eight-read routine.
