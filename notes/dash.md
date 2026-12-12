# First-room pipe window in 368 NTSC movement ticks

`Speedrun.World11.Dash.pipe_optimal` proves that the least time to put
both horizontal foot probes in the pipe columns is **368 ticks** under
[Dash.Step](../Speedrun/Dash.lean). The target is the half-open interval
[234496, 236800) in 1/256 pixels. The proof includes a
[checked witness](../Speedrun/DashWitness.lean). At step 367 even the
upper bound reaches only 234416, missing by 80 subpixels. The QuickNES
witness reaches 234512 at step 368, 16 subpixels inside the window.

This closes the eight-tick gap in the [relaxed estimate](pipe-search.md)
by adding hypotheses about opening acceleration and facing direction.
It is independent of the Rust search. The emulator supplies the witness
and tests the hypotheses. Universal inclusion of emulator paths remains
open, including possible unusual entrances, collisions, lag and pauses.
The target tests horizontal position only. The witness actually enters
the pipe, but the theorem omits vertical alignment and Down. Other room
exits and the remaining rooms require separate arguments.

Walkathon is a separate follow-up. Once its admissible inputs and
timing convention are fixed, any subset of the current trajectories
inherits the lower bound. Attaining it requires a witness legal in
that category. A tighter bound may require new speed and acceleration
lemmas. The parser proofs do not depend on the choice of controller
schedule.

## From controller inputs to the bound

[`Accel.pipe_optimal`](../Speedrun/AccelWitness.lean) proves the same
minimum using [an executable horizontal update](../Speedrun/AccelModel.lean)
for the first 32 calls. It starts with zero speed, force and run timer.
It takes saved pad bits, whether the player entered the tick on the
ground and whether the air routine runs. This allows extra choices,
including simultaneous Left and Right. Down can suppress the direction
mask while the skid test still sees the original pad.

[`Frame.rule`](../Speedrun/AccelModel.lean) establishes the conditions
on table selection, skidding and friction. [The induction](../Speedrun/Accel.lean)
also covers a fast leftward run that sets the running flag before tick
22. It takes too long to reverse from there to beat the rightward bound.
[`Route.projects`](../Speedrun/AccelRoute.lean) uses the jump inequalities
for any early return to ground. A jump lasting at least 21 ticks can
only finish before tick 22 if it started immediately, in which case
the player still faces right. This supplies the air constraint.

The attaining inputs reach 19984 subpixels after 32 calls. From there
the witness uses the recorded positions. The theorem still assumes the
opening runs without horizontal corrections, early landings respect
the flat-ground jump bounds and later movement gains at most 640
subpixels per call. It does not verify the translation from ROM code.

[`Candidate.lower`](../Speedrun/AccelCutoff.lean) relaxes those assumptions
for routes that lose too much ground. To reach 234496 by tick 367 a
route needs at least 256 subpixels after tick one and another 640 per
tick on that minimum line. A step ending below the line may do anything.
This includes a clamp anywhere in pixel zero, even with all 255 fractional
subpixels retained. Every step ending on or above the line must satisfy
the cap, including an attempted return from below. Induction backwards
from an early arrival then puts every step on or above the line.
The room clock needs only an abstract arrival of the right duration,
so `Candidate.arrival` can pad the 368-tick witness for slower routes.

## Checking movement code against a local cartridge

Run from the repository root with the World NTSC ZIP. These checks
use no movie or sampled states.

```sh
nice ionice -c 3 lake build
nice ionice -c 3 uv run --no-project tools/prove_accel.py \
  'Super Mario Bros. (World).zip'
nice ionice -c 3 uv run --no-project tools/check_accel_calls.py \
  'Super Mario Bros. (World).zip'
nice ionice -c 3 uv run --no-project tools/check_pad_calls.py \
  'Super Mario Bros. (World).zip'
nice ionice -c 3 uv run --no-project tools/check_impede.py \
  'Super Mario Bros. (World).zip'
```

The first script checks the PRG digest and inserts the relevant local
code and tables into a temporary Lean file. The ordinary
build checks the interpreter and the general theorems. Running the
script also proves their premises for this cartridge. The local
[template](../tools/selector-proof.lean.in) reduces the instruction
tree and proves the remaining symbolic tests with `grind`. Lean checks
the proof against the original interpreter expression. All 37 axiom
reports must contain only `propext`, `Classical.choice` and `Quot.sound`.

* $B0E9 splits the saved pad into A/B and directional inputs. Down
  suppresses horizontal input on the ground, before testing for a jump.
  The saved pad itself is still available to the skid test.
* $B329 handles crouching. $B450 tests whether A initiates a jump.
  The [jump proof](../Speedrun/LaunchBlock.lean) covers all ten bytes
  the selector reads on entry, including the updated movement state,
  and the five vertical initialisation bytes described below.
* $B51C selects both speed limits and the two acceleration bytes and
  updates the running timer. The proof assumes non-water terrain and
  excludes engine subroutine 7. It includes air movement.
* $B58F updates the running flag, movement direction, speed and force
  during ground movement. Changing the skid threshold from 11 to 10
  prevents the reset on a checked speed-10 reversal.
* $B35D and $B3AC distinguish a ground release, which brakes, from an
  air release, which skips friction. The [call sites](../Speedrun/MotionBlock.lean)
  also distinguish raw neutral from a direction blocked by collision.
* $B5CC computes friction, preserves the new fractional force when
  clamping speed, and writes absolute speed. $BF09 integrates the
  speed, including page crossings and the jumpspring bypass.
* $DF4B corrects a wall collision. It can add one pixel only when the
  player is stopped or moving left.
* $B141 updates direction based on the sign of the speed byte. Zero
  preserves the previous direction even with a nonzero fractional force.

The [contracts](../Speedrun/SelectorSpec.lean) quantify over all RAM
values and incoming A, Y, zero, negative and carry. The combined
[`selectorChain` proof](../Speedrun/SelectorChain.lean) starts at $B0E9
and derives the direction mask, B input and air decision for the
[selector model](../Speedrun/SelectorModel.lean). It assumes non-water,
non-climbing play outside engine subroutines 7 and 11. The absolute
speed, running flag, movement direction, facing and decremented timer
must match the frame on entry. The animation and direction proofs
remain separate. Proving the entry conditions on every reachable call
and connecting the intervening routines remain open.

The [motion proof](../Speedrun/MotionCap.lean) starts after ground
animation or at the air input check. Given the model's starting
position, post-skid velocity, direction mask and physics parameters,
with no masked-out input or active spring, it proves the position and
velocity of `Frame.next` modulo 24-bit position wrap. Separately,
`motionCap` permits collision masking and springs. It requires speed
in range, a legal NTSC table, a two-bit effective direction and at
least 640 subpixels of room before leftward wrap through page zero.

[`correctedCap`](../Speedrun/Impede.lean) extends this to one wall
correction when position and signed speed have stayed unchanged since
movement. Other RAM may change.

[`backgroundSafe`](../Speedrun/Background.lean) checks the local
control flow of PlayerBGCollision ($DC64–$DE02). Lean checks a list of
192 instruction starts against the PRG. Every branch admits both
successors and the proof covers every finite returning or tail-exiting
path, with no bound on loop iterations. The foot check can jump to
$DF4B at $DD41. The side check can call it at $DDFF, immediately
followed by RTS. Neither path can reach a second direct correction.
Redirecting the state store at $DC84 to the speed byte or changing
the RTS at $DE02 to a JSR opcode invalidates the certificate.

[`backgroundCap`](../Speedrun/BackgroundCap.lean) composes this result
with movement. It assumes position and signed speed survive until
$DC64 and through the eleven listed helper destinations. Direct stores
may write any byte to their decoded RAM addresses. The proof allows
both correction sites and paths without a correction. It excludes
external transfers to coin ($DE05), axe ($DE0E) and climbing ($DE2E)
handlers. The local decoder assumes normal call returns and an intact
stack. Its correspondence to CPU execution, the helper contracts and
the treatment of those three exits remain to be proved. The separate
platform collision call at $DC11 lies outside this result. A bound for
one background invocation therefore leaves the whole tick open.

[`ordinaryCap`](../Speedrun/Helper.lean) narrows the eleven helper
contracts to one. A second certificate checks 147 instruction starts
for ten helpers, recursively including the callees of JSR. It checks
both the BIT at $E3EB and the overlapping LDA at $E3EC. Every store
has a fixed RAM address and misses the position, speed, force and
absolute speed bytes. Both a nested store redirected to $86 and a
nested JSR redirected to $DF4B fail the certificate. The proof
assumes matched calls and returns and ignores stack page traffic.

The remaining helper in `ordinaryCap` is PlayerHeadCollision at $BCED. Its indexed
stores need bounds on the block slot and VRAM offset, among others.
For instance, at $BCFA, X = $31 would make STA $26,X target $57.
This is an alias in unconstrained RAM. Its reachability is unproved.

[`headDispatch`](../Speedrun/HeadDispatch.lean) rules out jumping
outside the intended handler set at one indirect jump within that
helper. Starting at $BDB1 with arbitrary registers and RAM, the
matcher either returns with carry clear or returns Y below 14.
On the first path the branch reaches RTS at $BDE7. On the second,
the remapping yields A below 9 at the JSR at $BDBD. JumpEngine
consumes the normal return address $BDBF from the stack and reads a
word from the ROM. Lean checks the JMP ($0006) instruction at $8E16
and bounds the word to $BDD2, $BB38, $BDD8, $BDDF or $BDD5. This
assumes intact return bytes and uninterrupted binary execution.
The theorem ends at the handler entry.

```sh
nice ionice -c 3 uv run tools/check_head.py 'Super Mario Bros. (World).zip'
```

In py65, all 256 metatiles with both carry values and stack pointers
$00, $01 and $FD gave the expected destination and restored stack
pointer. Of 1,536 cases, 1,452 bypassed dispatch. The other destination
counts in the order above were 18, 24, 18, 12 and 12. Flipping the low
bit at $BDC0 changed the destination for $C1 from $BDD2 to $BDD3.

[`blockCap`](../Speedrun/BlockWrites.lean) replaces that last helper
contract with conditions on the addresses of indexed writes. It
includes coin exits at $DE05. Axe and climbing exits remain outside
the theorem. Lean checks 470 candidate instruction starts, following
both branches and nested calls. At the indirect jump it allows any
target reachable from any matcher input. The store analysis includes
the JumpEngine scratch writes. It assumes matched returns elsewhere,
an intact stack and the same projection from CPU execution as above.

The following limits apply at each store, including stores in loops.
All store values are arbitrary. The index assumptions still need
proof for reachable game states.

| Store group | Allowed index or address |
| --- | --- |
| Block graphic updates through $8B02 | Y ≤ 245 |
| Status bar updates through $8F55 | X ≤ 251 |
| Digit store at $8F75 | Y ≤ 40 |
| Digit modifiers through $8F91 | any X |
| Vine list at $B93E | Y ≤ 101 |
| Sprite slots in vine and coin routines | X or Y ≤ 8 |
| Leading digit at $BC43 | any Y |
| Indexed block-object stores | X ≤ 1 |
| Indirect stores through ($06),Y | $0500–$06FE |

[`bufferPointer`](../Speedrun/Buffer.lean) checks the calculation from
$E404 through the return of $9BE1. For any accumulator and carry the
pointer is in $0500–$050F or $05D0–$05DF. This proves the high byte
is 5 at probe return. Preservation until the actual store remains open.

```sh
nice ionice -c 3 uv run --no-project tools/check_head_writes.py \
  'Super Mario Bros. (World).zip' --observations /tmp/head-index.txt
nice ionice -c 3 lake env lean --run tools/check-head-writes.lean /tmp/head-index.txt
```

Keep the observations local. Each row includes the instruction bytes.
The py65 test checked all 512 probe inputs and detected a changed
high-byte table entry. It then ran 4,032 head-block and 128 coin cases
with NES RAM mirroring. None wrote horizontal state. The runs reached
all five dispatch destinations. In the coin-above cases, coin erasure
reused $05 before the matcher and the original item dispatch was
skipped. The runs are synthetic routine calls with selected RAM inputs.

A fresh paired check at pointer $05D7, row $70, offset 7 and block
slot 1 covered all fourteen matched tiles. Without the upper coin the
matcher received the original tile from $BD53. With the coin it
received $26 from $8AC9 in all fourteen cases. The test records the
most recent write to $05 at $BDB1. Checking the final write instead
failed because JumpEngine itself later writes $05 at $8E0A.

The first index comparison rejected six observations at $BC43 because
the initial model treated Y as a sprite slot. The ROM loads Y from
$0300 and writes $02FB,Y, so even Y = 255 reaches only $03FA. Allowing
all Y there admitted all 237 distinct bounded writes. Ten deliberately
invalid cases changed horizontal state and failed the range checks.
These include mirrored writes through the digit and block-buffer
addresses. Their reachability in play is unknown.

### Carrying the block slot from setup to the pipe

[`indexedPipe`](../Speedrun/IndexPipe.lean) derives the 368-tick lower
bound for a projected sequence of NTSC movement and collision calls.
It supplies the per-tick cap to `Candidate.lower`. The earlier opening
step and floor conditions remain assumptions. Each tick requires
the speed bounds, physics table, filtered input and left margin of
`motionCap`. Between movement and collision the projection preserves
position, signed speed and the block slot. From collision exit to the
next movement call it preserves the slot and allows no rightward gain.
This still leaves the surrounding ROM code to verify, including screen
clamping and platform collisions. The model excludes axe and climbing
tails and requires an ordinary collision path on every tick.

The [setup loop](../Speedrun/Setup.lean) at $9071 clears all 256 bytes
of page three, including $03EE, regardless of initial RAM. This proof
ends at $907D and assumes the slot survives to the first movement call.
The motion and [background proofs](../Speedrun/IndexCap.lean) then
carry the bound $03EE ≤ 1 forwards. The former checks the full RAM
updates of friction and motion. The latter includes the returned RAM
of the wall handler.

The [index proof](../Speedrun/IndexProof.lean) checks the register
bounds at the same 470 instruction starts as `blockCap`. A slot load
supplies X ≤ 1, and the final XOR with 1 preserves the slot bound.
The sprite scan starts at Y = 8. After decrement, CPY and the taken
back edge imply Y ≥ 6. On the other branch the routine reloads 8.
The caller saves X to $08 across scoring. The proof tracks that byte
through nested calls when the caller needs the slot back. The vine
sprite uses X = 5. The ROM checks reject changing XOR to 2, saving
to $09 or reversing the scan branch.

This removes the per-store block and sprite slot assumptions. To
protect $03EE as well as the movement bytes, the remaining external
limits are Y ≤ 227 for the block graphics writer, X ≤ 233 for status
updates, Y ≤ 242 for $BC43, Y ≤ 83 for the vine list and Y ≤ 40 for
digits. The indirect address range is unchanged. The observation
checker uses these tighter limits. All 237 distinct bounded writes
still fit, and it rejects the same ten aliases.

```sh
nice ionice -c 3 uv run --no-project tools/check_slots.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' > /tmp/slots.txt
```

Seeds 1024–1087 each generate an 800-frame power-on run. All 64
showed $03EE = $1D and $0398 = $E4 on title frame 28, both cleared
on frame 29 and zero at first control on frame 194. Of 51,200 frame
boundaries, 27,541 had mode 1, task 3, world and level zero and engine
8. Every such slot was 0 or 1, with 30 changes between consecutive
qualifying frames. This checks the frame boundary projection only.

### Score and graphics writes

[`scorePipe`](../Speedrun/ScorePipe.lean) derives the same 368-tick
bound with a more detailed model of collision calls. It requires
CurrentPlayer ($0753) to be 0 or 1 and the vine count ($0398) to be
at most 83 at each background entry. The opening, intervening code
and stack assumptions of `indexedPipe` still apply.

* The [score loop](../Speedrun/Score.lean) reads the player byte
  and indexes the two ROM tables. Coin indices start at 23 or 29,
  score indices at 11 or 17. At $8F75, X is at most 5 and
  X + 6 ≤ Y ≤ 29. The sign flag from DEX prevents another iteration
  after X wraps. The certificate includes carry and borrow paths.
* The [background checker](../Speedrun/ScoreBackground.lean) follows
  the three probe entries through branches to coin and head-hit
  handlers. It imposes no pointer constraint at background entry.
  The [probe projection](../Speedrun/ProbeTrace.lean) uses the
  interpreter's two result bytes at the $E408 call, with arbitrary
  inputs at $E404. The high byte remains 5 until each indirect store.
  The item dispatch can reuse $07 after the last such store. Any
  subsequent coin exit needs a fresh probe.
* The vine list store uses Y loaded from $0398. The only remaining
  per-store limits in the [address model](../Speedrun/ScoreStore.lean)
  are the graphics offsets. To protect the vine count they are now
  141 for the block writer, 147 for the status writer and 156 at
  $BC43. Each gives a maximum address of $0397. The graphics proof below derives them
  from local growth contracts and a single cursor bound at entry. The index observation check still admits all
  237 bounded writes and rejects all ten alias controls.

```sh
nice ionice -c 3 uv run --no-project tools/check_digits.py \
  'Super Mario Bros. (World).zip'
```

The py65 sweep used all 65,536 pairs of uniform digit and modifier
bytes for each table and player. Each run wrote six descending indices.
For each of the four combinations, 2,560 runs took neither arithmetic
path, 29,952 took only carry, 32,512 took only borrow and 512 took
both. Title mode skipped the writes. Changing the second score offset
to 128 redirected the first write to $0857. These are synthetic calls
and the test varies the two repeated bytes, not every mixed array.

### Graphics queue budget

[`graphicsBudget`](../Speedrun/GraphicsPath.lean) bounds the total
allowance for head and coin calls on any modelled ordinary background
path by 64. [The helper proof](../Speedrun/Graphics.lean) checks a
remaining allowance at each instruction. A call must cover both its
callee and its continuation. A branch must cover either successor.
The head handler can spend 46, including two score updates of 18 each
and a block draw of 10. The coin exit can spend another 18. The ROM
checker also rejects a second head call at $DCE7 and a back edge from
$8642 to the cursor store.

`graphicsPipe` gives the same conditional 368-tick bound. At each
background entry assume $0300 ≤ 76. Let u be the current primary
cursor. The secondary buffer uses a fixed drawing offset of $41. The
[register proof](../Speedrun/Status.lean) now derives the local
bounds in `Graphics.contract`. The [instruction checker](../Speedrun/StatusCode.lean)
verifies the relevant opcodes, operands, branches and table values.

* $8F16 and $8F18 restrict a successful status lookup to six fields.
  The ROM gives widths 6, 6, 6, 2, 2 and 3. At the top of the loop
  $03 is positive and X + $03 ≤ u + 6. INX temporarily increases
  the sum by one, then DEC restores the bound. The zero flag gates
  the back edge. The last three increments give X ≤ u + 9 at $8F5B.
* $BC43 uses Y loaded from $0300. If Y is five, $02FB + Y points
  back at $0300. The read at $BC3C then returns five and BNE skips
  the write. This rules out the alias even for an empty score.
* The queued caller of $8A97 supplies 1 ≤ Y ≤ u + 1. The other
  caller uses Y = 65. The callee saves Y
  in $01 and restores it before the eleven stores. Even the write
  based at $0300 misses the cursor. The returned Y lets the queued
  caller subtract one, clear carry and add ten, so $863F writes
  at most u + 10.
* The live pointer and score invariants exclude other cursor aliases.
  In particular the three indirect block writes use $07 = 5.

This leaves no per-store graphics bounds in the hypotheses of
`graphicsPipe`. The trace still assumes the selected instruction
effects, matched returns, normal collision exits and the entry limits.
The queue history proof below derives $0300 ≤ 76 under explicit
assumptions about the preceding updates.

```sh
nice ionice -c 3 uv run --no-project tools/check_status.py \
  'Super Mario Bros. (World).zip' > /tmp/status.txt
nice ionice -c 3 uv run --no-project tools/check_renderer.py \
  'Super Mario Bros. (World).zip' > /tmp/renderer.txt
```

In py65 all 65,536 input accumulator and cursor pairs at $8F11
matched the predicted sequence of graphics addresses and final cursor.
24,576 drew a field, including 688 cursor wraps. The other 40,960
skipped drawing. At $BC39 the 511 consistent cases with a zero or
nonzero test byte gave 255 blank writes and 256 skips. Moving the
read one byte earlier made Y = 5 overwrite the cursor with 36.

The renderer sweep crossed both callers, four area types, two block
pointer low bytes and all 256 cursors. All 4,096 calls matched the
addresses, restored Y, final Y and cursor. Of the queued calls, 80
wrapped the cursor. All eight queued calls starting at 255 wrapped Y
to zero and wrote the cursor twice. These calls are outside the entry
limit. Changing the saved-Y reload or a status width broke the
corresponding emulator checks.

```sh
nice ionice -c 3 uv run --no-project tools/check_graphics.py \
  'Super Mario Bros. (World).zip' /tmp/graphics.jsonl
```

The py65 run repeated each of 4,160 generated cases at its original
offset, 5, 76 and the handler's maximum entry offset (94 or 122).
All 16,640 calls passed. Head calls grew by 10, 24 or 38 bytes
(6,144, 9,216 and 768 calls respectively). All 512 coin calls grew
by 14. The checker rejects four injected violations. An initial test
harness selected direct scratch writes as indexed graphics stores.
The revised check selects the five status stores by instruction address.

To sample actual collision entries, build a second copy of the
[QuickNES checkout](../tools/README.md) with
[`quicknes-graphics.patch`](../tools/quicknes-graphics.patch) applied
using `git apply --unidiff-zero` at the pinned commit. Build both
with the same compiler and flags.

```sh
nice ionice -c 3 uv run --no-project tools/check_graphics_entry.py \
  /stock/quicknes_libretro.so /traced/quicknes_libretro.so \
  'Super Mario Bros. (World).zip' > /tmp/graphics-entry.txt
nice ionice -c 3 uv run --no-project tools/check_queue_history.py \
  /tmp/graphics-entry.txt
```

### Which queue survives the frame interrupt?

[`queueReset`](../Speedrun/QueueReset.lean) executes $80C6 through
$80DD after UpdateScreen returns. If $0773 equals six it clears
$0340 and $0341, preserving $0300. Otherwise it clears $0300 and
$0301, preserving $0340. Both paths clear $0773. The theorem covers
arbitrary incoming RAM and registers at that point. It does not model
the preceding interrupt code or the later calls before collision.

```sh
nice ionice -c 3 uv run --no-project tools/check_queue_reset.py \
  'Super Mario Bros. (World).zip' > /tmp/queue-reset.txt
```

The py65 sweep crossed all 256 controls with both cursors independently
set to 0 or 255. All 1,024 write sequences agreed. Zeroing the second
table entry at $8081 redirected the control-six clear to $0300.

The patched QuickNES core samples before instructions. The script
checks both cursors and $0773 at $80DE against the state at $80C6 and
records changes in $0300 between instructions. The previous PC is
only meaningful within a continuous replay. History starts after the
first observed reset and restarts after each primary clear. Collision
entries are sampled before $DC64 with mode 1, task 3, world and level
0 and engine 8.

| Seeds | Paired resets | Collision entries | Nonzero $0300 | Peak $0300 |
|---|---:|---:|---:|---:|
| 1088–1151 | 50,782 | 24,758 | 798 | 37 |
| 1152–1215 | 50,793 | 28,384 | 982 | 37 |
| 1216–1279 | 50,785 | 26,948 | 891 | 31 |
| 1280–1343 | 50,783 | 26,062 | 912 | 24 |
| 1344–1407 | 50,782 | 24,978 | 831 | 24 |
| 1408–1471 | 50,784 | 25,978 | 914 | 37 |

All reset pairs agreed. The stock and instrumented cores had identical
2 KiB RAM after all 307,200 paired frames. The first two batches were
exploratory. The four subsequent batches replicated three observations.

* Every nonzero entry followed a reset that selected the other queue.
* No cursor change was observed between reset exit and collision entry.
* At collision entry at most three consecutive resets had selected
  the other queue.

The only PCs seen changing the cursor in the histories of nonzero
entries were $863F, $8F5B and $8A26 (palette rotation). There were
224 head calls and no $DE05 exits under the collision filter. These
are correlated observations within 384 generated input schedules.

### Bounding the cursor from earlier frames

[`queuePipe`](../Speedrun/QueuePipe.lean) replaces the cursor hypothesis
at every collision with an initially empty primary queue, an initial
task below eight and [transitions](../Speedrun/QueueHistory.lean)
between successive collision entries. The 368-tick result remains
conditional on the movement and collision assumptions above.

The [scroll gate](../Speedrun/AreaCycle.lean) at $AF6F skips parsing
if $0773 is already six. This can happen after removing a coin. Such a
bypass selects the secondary queue without decreasing the task number.
The [streak proof](../Speedrun/AreaStreak.lean) checks the gate, task
initialisation, eight dispatch targets, column code and decrement.
At most three secondary selections plus the number of bypasses
can occur consecutively if area construction cannot select six.
Allowing it to select six raises the constant to seven.

[AreaWrites](../Speedrun/AreaWrites.lean) checks the reachable writes
from $93FC, $88AE and $896A using a paged list of instruction addresses.
Each outgoing branch must remain inside the certificate. Calls must
return to their matching continuation. The cartridge check executes
JumpEngine up to its indirect jump for all 47 object and three style
indices and checks the target and both scratch pointers. A separate
check verifies the indirect jump instruction. The trace admits all
these destinations, arbitrary branch choices and arbitrary data for
ordinary stores. It pairs each immediate control load with its store.
[Induction](../Speedrun/AreaPreserve.lean) proves that all three
helpers preserve $071F. The renderers select six, while construction
cannot turn a different control into six. The axe path writes eight.
[AreaRun](../Speedrun/AreaRun.lean) supplies these results to the gate
proof. The driver also checks rejection of a changed axe immediate
and a metatile store redirected to $071F.

The projection still requires matched calls, bounded dispatch indices
and restrictions on indexed writes. Metatile indices at $06A1 and
$06A2 may reach 124, and indices at $072D, $0730 and $0736 may reach
60. The indirect write at $94F7 admits any address from $0500 through
$06FE. A separate cartridge theorem `areaPointer` checks $92DB and
$94D6 through the return from $9BE1. If $06A0 survives between those
routines, the pointer high byte is five. This leaves initialisation,
survival of the column and preservation of the pointer through the
loop to prove before removing the indirect address assumption.

The tighter result enters `queuePipe`. On intervals that retain the
primary queue, the model assumes one frame-counter increment modulo
eight, the matching parser task and control projections, and a complete
[history of writes](../Speedrun/QueueBatch.lean). Unmodelled code must
preserve the cursor. Each interval permits one queued draw, at most
one palette call, and a batch of numeric fields in either order around
the palette call. Between primary clears there can be at most three
bypasses and at most four fields and bypasses combined. These count
limits and the trace assumptions still need proofs from gameplay.

With k bypasses the cursor can survive at most 3 + k intervals.
The [palette proof](../Speedrun/Palette.lean) gives exactly seven
bytes when the frame counter is divisible by eight and the cursor
is at most 48. Otherwise it gives zero. At most one update fits in
six intervals. The cursor is thus bounded by
`10(3 + k) + 9(4 − k) + 7 = 73 + k ≤ 76`.
After a primary clear, the model requires that the zero cursor survive
to collision entry and the task be below eight.

```sh
nice ionice -c 3 uv run --no-project tools/check_area_cycle.py \
  'Super Mario Bros. (World).zip' > /tmp/area-cycle.txt
nice ionice -c 3 uv run --no-project tools/check_palette.py \
  'Super Mario Bros. (World).zip' > /tmp/area-palette.txt
```

The parser test in py65 crossed all eight tasks, every scroll byte,
every incoming control and helper outputs zero and six. The column
routine ran in full. Area construction and both rendering routines
used return stubs. All 1,048,576 cases matched, and redirecting task
index four broke the prediction. All 65,536 palette frame and cursor
pairs matched the full writes, with 1,568 updates. Raising the
threshold admitted cursor 49 as expected.

QuickNES ran the original helpers. All 157,413 ordinary scroll gates
matched the predicted task and control. No ordinary gate started
with control six. The replay therefore gives no gameplay coverage
for a bypass. Of 157,108 ordinary collision entries, 384 were first
entries and 171 followed gaps. Every gap contained a primary clear
and ended with cursor zero. Among the consecutive pairs, 133,496
cleared the primary queue and 23,057 retained it. The history checker
tests observed counters, calls and cursor changes. It does not prove
a full Lean execution trace exists for every sample.

For the helper tests, apply
[`quicknes-area.patch`](../tools/quicknes-area.patch) with
`git apply --unidiff-zero` to a separate clean copy of the same pinned
QuickNES checkout. Build with the same flags as the stock core.

```sh
nice ionice -c 3 uv run --no-project tools/check_area_writes.py \
  /stock/quicknes_libretro.so /area/quicknes_libretro.so \
  'Super Mario Bros. (World).zip' > /tmp/area-writes.txt
```

The question was whether any ordinary 1-1 gate violated a helper
return, dispatch or address bound. One mismatch would invalidate the
corresponding prediction. Each schedule used 800 frames of
[`check_slots.schedule`](../tools/check_slots.py), including a fixed
startup and generated inputs biased towards rightward play. The first
64 schedules were prior cases, the second 64 fresh cases, and the
third 64 a further check after adding column tracking. These are
correlated observations within schedules. The hook records only
mode 1, task 3, world and level zero, engine 8. Stock and instrumented
CPU RAM agreed after all 153,600 frames. The initial Python harness
retained views into the reusable C array and reported unmatched
returns. Copying each row before the next frame fixed this.

| Seeds | Gates | Construction | Prior column visible | Render | Attributes |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1088–1151 | 24,810 | 1,448 | 1,374 | 2,875 | 704 |
| 1472–1535 | 27,416 | 1,678 | 1,607 | 3,339 | 824 |
| 1536–1599 | 25,279 | 1,536 | 1,467 | 3,058 | 753 |

All 60,606 indirect writes used page five with the predicted low
byte and offsets 0, 16, …, 192. In 214 construction calls there was
no observed column update since the start or last gap. The checker
used the current column in those cases. Maximum metatile, active
object and dispatch indices were 12, 2 and 25 in every group.
No schedule exercised style dispatch or the axe store. With Python
3.14.2 the observation file has SHA-256
`026c368196ce01c6182dd93fd94a6d20b288ba0a8bad1a624ca7884914c404e5`.

The script also walks the helper paths with the py65 disassembler.
It steps all 26 absolute indexed stores into pages six and seven at
index zero and at the assumed maximum. Two synthetic counterexamples
show why simply admitting larger indices fails. At $98D9, X = 125
overwrites $071F. At $9783, X = 61 overwrites $0773. Neither test
establishes that gameplay can supply those values.

The same script separately steps py65 through every object and style
dispatch and the axe store. It tests both page carry cases of the
column routine for each of 256 incoming block columns, then runs
pointer setup and all thirteen writes with generated tile data.
Synthetic controls check rejection of missing gates, missing returns,
wrong dispatch, changed task or selector, out-of-range indices and a
wrong pointer page. These tests leave reachability of the assumed
bounds open.

An initial probe at $8A6B missed 62 cursor changes across seeds
1088–1407. Block replacement calls $8A6D directly. The proof and
probe now start at this shared entry. All original schedules and
fresh seeds 1408–1471 passed. Removing a corresponding call from
the recorded rows triggered a failure for each of the three writers.

The [interpreter](../Speedrun/Selector.lean) covers the instructions and
flags needed here. It checks the modelled JSR destinations and uses a
separate stack for the paired PHA and PLA during movement. It assumes
uninterrupted binary arithmetic, ordinary RAM and fixed cartridge
tables. It omits stack-page side effects, return-address handling,
cycle timing and the rest of the caller.
The extraction script and the instruction semantics remain trusted.

The second script independently runs the same routines in py65 and
compares them with the executable Lean model. All 172,032 selector
and 69,120 animation cases matched. The cases cross boundary speeds,
both extremes of fractional force and different controller histories
represented by direction, facing, timer and running state. Mutating
the air, skid and running thresholds in memory changed the expected
outputs in all three controls.

The third script compares exact py65 RAM write sequences for 76,800
pad cases and all 65,536 speed and previous-direction pairs. It also
exercises the engine-11 bypass and water-specific height checks.
Another 12,288 cases check jump setup across every absolute speed
byte, three movement states and both settings of A, previous A,
spring and size. All cases agreed and all seven mutations were detected.

The fourth script checked 152,576 wall-handler calls and detected five
mutations. At raw speed 128 (−128), comparing with one produces 127
after wrap. The right branch clears the collision bit without pushing.
The signed correction lemma assumes speed at least −40 and the movement
proof supplies this bound. See [the movement checks](surface-bound.md)
for the separate NTSC and PAL comparisons.

## Why the constraints matter

Tick zero is QuickNES post-frame 194 at x = 40 with zero packed
velocity. Count movement calls. The first 32 occur on unobstructed
ground or in the air above it. The model assumes no forward pushes
there. It charges at most 16 subpixels per positive speed unit. After
tick 32 only the 640-subpixel net cap is required.

Velocity is 256 times signed speed plus the force byte. At rest the
opening direction is zero and facing is right. The first gain can be
304, twice the walking adder. The speed-25 threshold for running in
the air corresponds to 6400. The following constraints come from
reading the NTSC routines, with the remaining translation obligations
made explicit in `early` and `late`.

* On the ground, running can add 228 facing right and 456 when
  turning. Accelerating right with the running table normally sets
  facing right. Both directions can select rightward acceleration
  while storing a different facing value, but use the walking table
  when moving right. Below speed 11 (2816 packed), a direction
  mismatch can clear speed and force in `GetPlayerAnimSpeed`. The
  early rule allows small results up to 711 (255 + 456), tightened
  to 532 on the second tick. The second tick has yet to build up
  running speed or a positive speed with a non-right moving direction.
  A neutral input can preserve a non-right facing value and brake
  without the skid reset. The early rule also allows an ordinary
  non-right state to remain ordinary non-right with non-increasing
  velocity. The velocity ceiling in this class is non-decreasing, so
  this case leaves the inductive bound unchanged.
* In a low-speed jump, facing is preserved. The early walking adder
  is 152 or 304. The high byte clips to 24 so the result is at most
  6399. A non-right jump cannot start on tick one since jumping skips
  the ground facing update. If started on tick two or later it cannot
  resume grounded movement before tick 23. The landing call itself
  still uses airborne movement.
* After tick 22 the model allows immediate new jumps. Above the
  walking cap, switching from right to another facing costs at least
  152. Keeping the doubled running gain in the air requires an
  incoming speed of at least 25. After tick 26 the bound only uses
  the [456 acceleration inequality](surface-bound.md).

Lean checks that these transition inequalities preserve the velocity
ceilings by induction. At step 32 the resulting position ceiling is
20016. The witness is at 19984. Even giving the ceiling full running
speed thereafter leaves it short at 367.

## Vertical check

[Jump.landing](../Speedrun/OpeningJump.lean) proves a lower bound of
21 movement calls from launch through landing, assuming a floor at
the launch height or lower and ordinary vertical updates. It bounds
the position increment by current velocity and the next velocity by
adding the maximum applicable gravity. The jump origin test keeps
the initial gravity small even if A is immediately released.
The three NTSC non-swimming rows after merging duplicates give the
following upper bounds in units of 1/256 pixel, positive downwards.

| Absolute speed | Launch | First gravity | Later gravity | Height change at tick 20, upper bound |
| --- | ---: | ---: | ---: | ---: |
| 0–15 | −1024 | 32 | 112 | −720 |
| 16–24 | −1024 | 30 | 96 | −3494 |
| 25 and above | −1280 | 40 | 144 | −216 |

[`Flight.landing`](../Speedrun/LaunchBound.lean) obtains the initial
fractional position, packed velocity and both gravity constants from
the cartridge proof. It starts with a non-swimming take-off at $B450
and reads those bytes on arrival at $B51C. The branches at absolute
speeds 9 and 28 select duplicate rows. `Flight.flat` supplies the
opening route's landing hypothesis for a continuous air segment.
The later vertical updates and floor conditions remain assumptions.

## Emulator checks

Use the [QuickNES setup](../tools/README.md) and the NTSC World ROM.
The test unit is an opening input sequence. Any failed step,
reference projection mismatch or early landing fails the check.

```sh
nice ionice lake build
nice ionice uv run --no-project tools/dash_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee-supermariobros,warped.fm2 > /tmp/dash.txt 2> /tmp/jumps.txt
nice ionice lake env lean --run tools/dash.lean /tmp/dash.txt
```

The first file records each case, tick, position, packed velocity and
class. The second records each tap, absolute launch speed, displacement
and velocity after 20 calls. The reference contributes 368 steps.
Another 578 openings start independently from power on with Start on
row 40. They include taps on ticks 1–32 with two choices of initial
direction mask, generated directional holds with seeds 0–511, and two
neutral coasts. Start is excluded during movement. The first pass with
seeds 0–255 classified landing by post-state only. That failed at tick
22 on the reference and `tap2-192`. Counting the landing call as
airborne fixed both and passed on fresh seeds 256–511.

The two coasts hold Right+B for 14 or 16 ticks, press both directions
for one tick, and release. In `coast-14` the transition to tick 18
reduces packed velocity from 2812 to 2508 while retaining facing 3.
The previous rule rejected it because the incoming velocity was below
2816 and the result exceeded 711. The widened rule passed all 18,864
horizontal steps, including the two coasts. All 64 taps passed the
first 20 vertical checks across the three classes. The speed cap
reduced the fast tap displacement to −728.

The acceleration sampler adds held controller masks and short
braking, turning, jumping and Down schedules. It starts each case by
restoring the frame-194 state and checks full CPU RAM against a fresh
calibration replay before and after the batch. Its projection agreed
with the independent cold-boot runs on all 19,074 overlapping rows.

```sh
nice ionice uv run --no-project tools/accel_samples.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  > /tmp/accel.txt 2> /tmp/accel.log
nice ionice lake env lean --run tools/accel-check.lean /tmp/accel.txt
```

Lean matched all 52,352 transitions across 1,636 labelled openings.
It carries the horizontal state forward. The saved pad, previous
A/B and previous movement state determine the air decision in these
spring-free samples. The new state checks that prediction, including
761 launches and 284 landings. Lean compares position, packed velocity,
absolute speed, facing, movement direction, running flag, run timer,
both speed limits and the acceleration adder. Changing velocity or
the adder from 304 to 305 on the first step of `coast-14` triggered
a mismatch in separate tests. The sampler
also matched the controller and running timer updates against each
observed previous RAM state. Deliberate schedules use a single
transition before a fixed tail. Repeated transitions and longer input
histories have finite seed coverage. The 32-tick samples never touch
the left screen edge. In a separate held Left+B control, it clamps the
integer position at tick 37 and retains 16 fractional subpixels.
