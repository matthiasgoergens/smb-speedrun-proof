# How far must 1-2 scroll to enable World 4?

[WarpGate.threshold](../Speedrun/WarpGate.lean) proves a lower bound
of **2,816 pixels** for the largest screen origin before the World 4
pipe in the projected parser. [Wall.lower](../Speedrun/Wall.lean)
uses this theorem. The peak Mario position relative to that origin
still depends on the [movement and camera model](wall.md).

## Counting columns

The initial display has 24 metatile columns. Starting a batch
subtracts 32 pixels from the scroll counter and pays for two more
columns. The eight tasks count down, with object processing on the
calls leaving 7 and 3 tasks. A column advances every fourth call.
Pauses, stalled gates and lost counter credit are allowed.

Write s for the camera origin, r for unspent scroll, c for the
unwrapped column and t for tasks remaining. Lean proves

```
r + 16 × (c + ceil(t / 4)) ≤ s + 16 × 24
c + ceil(t / 4) is even.
```

Decoding the two-byte object stream at $AC37 gives a lock in column
178 and warp text in column 198. An even column cannot use the
second object call in a batch. Processing 198 requires paying for
200 columns including the initial 24, so s ≥ 16 × 176 = 2,816.
The projected meter reaches equality. Moving the warp command two
columns earlier in a synthetic stream admits 2,784 in the same model.

## Can the pipe select World 4 earlier?

The game uses the same list of active objects for enemies and
some invisible triggers. One slot holds the Warp Zone trigger
(type $34). Mario does not have to touch it.
When it activates, it increments the warp control byte $06D6.
In HappyLee's 1-2 replay this happens on tick 1,059.
The warp text writes 4 on tick 1,234. The order matters.
[pipeRows](../Speedrun/WarpGate.lean) checks the lookup for every
horizontal position.

| Control | Left pipe | Middle pipe | Right pipe |
| --- | --- | --- | --- |
| 0, before activation | No warp | No warp | No warp |
| 1, after activation | 36 | 5 | 36 |
| 4, after text | 4 | 3 | 2 |

World 36 is Minus World. The table describes destination selection
if Mario can enter a pipe at that time. It does not prove he can
reach the entrance. Lean allows either of two ways to account for
the increments.

* Consume the ordinary lock and warp commands in order, at most
  once each. The trigger needs a lock and clears it on activation.
  This assumes no other source of locks.
* Allow arbitrary locks. The enemy stream at $A0D8 contains one
  potential spawn of type $34. Assume each record spawns at most
  once and activation removes the trigger. This covers extra locks
  when the player falls below the screen.

Both models start with zero warp control. They exclude unmodelled
writes, arbitrary enemy generation, stream rewinds and recycled
records. Before the text write the proof bounds the control byte
by 2, which suffices to exclude World 4 at every horizontal position.

## What the local ROM check covers

Use the [QuickNES build and movies](../tools/README.md). Run from
the repository root with your World NTSC ROM.

```sh
nice ionice lake build
nice ionice uv run --no-project tools/check_warp.py \
  /path/to/quicknes_libretro.so 'Super Mario Bros. (World).zip' \
  /path/to/happylee.fm2 /path/to/maru-rtarules.fm2 > /tmp/warp.txt
nice ionice uv run --no-project tools/prove_accel.py 'Super Mario Bros. (World).zip'
```

[check_warp.py](../tools/check_warp.py) checks the PRG digest and
stream boundaries. It inserts local data and instructions into a
[temporary Lean file](../tools/warp-gate.lean.in). The kernel checks
the object and enemy projections and executes the destination lookup
starting at $DF0C. For zero control it must branch to $DF4A. For
1 and 2 it must reach $DF29 after the world store without selecting
World 4. A failed execution cannot satisfy these tests. A separate
positive control requires a successful World 4 store for control 4
and every low X byte below 96.

The same check verifies the scroll debit at $AF6F and column helper
at $92DB, assuming a valid column nybble and no page overflow.
[WarpMeter.parser_step](../Speedrun/WarpMeter.lean) connects the
existing task-counter proof to the meter. The larger ROM check
instantiates this result as `warpMeter`.

These local proofs still require correct initialisation, faithful
stream processing, no unexpected changes to the column or credit
by other helpers and a scroll counter funded by actual camera
motion. They do not prove that every CPU trace respects those
conditions or that every path to World 4 uses this lookup.

The same commands now check [the foot probes and pipe selection](pipe-contact.md).

## Replay results

The experiment asks whether any gate consumes unpaid scroll, any
command changes the register outside the model, or any World 4
entry beats the threshold. A single such event would matter.
Run both movies, the retimed Maru control and all 16 A/B/Left/Right
masks held for 45 ticks after tick 1,000 or 1,185 of each movie.
Follow each edit with Right+B through tick 1,340. Each of the 67
streams starts from power-on. The test observes the first room
until World 4 entry, room reset or the horizon. Output retains
individual frame observations.

| Outcome | Streams |
| --- | ---: |
| World 4 pipe | 3 |
| Fall followed by reset | 24 |
| Ordinary side-pipe transfer | 8 |
| Still in the room at the horizon | 32 |

There were 15 warp-text writes, 11 at scroll 2,816 and four at
2,817. Both unedited movies activated the text on tick 1,234.
The retimed edit activated it on tick 1,225. All three entered
World 4 with the camera at 2,816.

The initial late edits missed the fall-induced lock.
Adding the earlier edits exposed a lock at scroll 2,436 and a
subsequent increment on the neutral HappyLee variation. The game
sets the lock again while Mario falls. This motivated the separate
enemy accounting above. The harness continues checking the meter
during falls and checks for a World 4 transition after a room reset
through the horizon. The trials share prefixes and are coverage
checks, with no claim of independent sampling or exhaustiveness.

## Which warps can change the world?

The same command reads all 36 stage entries and both sets of pointer
tables for the 34 ordinary rooms. Python extracts streams from the
digest-checked PRG. [WarpRooms](../Speedrun/WarpRooms.lean) decodes
the world tags of row-14 enemy records and ignores bit 7 of the area
pointer. It allows any tagged transfer, even from a room the player
cannot reach. Lean checks that ordinary starts and transfers can
load each warp room only in the world shown.

| Area | World | Warp text column | Potential trigger spawns |
| --- | ---: | ---: | ---: |
| $40 underground | 1 | 198 | 1 |
| $41 underground | 4 | 230 | 1 |
| $2F ground | 4 | 70 | 0 |

The other 31 rooms contain neither source in the decoded streams.
Synthetic controls check that a wrongly tagged transfer, an extra
text command or an extra enemy invalidates the certificate.

[WarpEdges](../Speedrun/WarpEdges.lean) allows repeated text writes
and arbitrary scroll locks. With a cleared register and at most one
activation per potential spawn, the possible non-zero values are
1, 4 and 5 in World 1, and 1, 5 and 6 in World 4. In particular,
a second activation before the text in 1-2 could select World 8
but violates the spawn budget. The separate lock-based proof also
rules it out when commands are consumed once in order and all locks
come from those commands.

The local theorem `textWrite` executes $96F2 up to $9705 and
checks the register write for arbitrary world and area-type bytes.
The theorem `storedHop` runs the active lookup from $DF0C to $DF29
for every low X byte. It proves the byte stored at $075F, plus one,
is a destination allowed by [Hop](../Speedrun/WarpRoute.lean).
That includes 36, the Minus World. The graph still assumes that
there is no way back from 36 to a finishing route.

This result assumes ordinary table indexing, correctly tagged loads,
a matching room type and world at each text write, the modelled
parser and spawn limits, and no other changes to the register.
It does not verify the Python extraction, all CPU paths into the
lookup, the subsequent area load or every write to the world byte.

## Can one warp record fire twice?

[WarpSpawn.account](../Speedrun/WarpSpawn.lean) proves the following
invariant between room loads.

    activations + live warp slots + unread warp records
        ≤ warp records at load

The model consumes ordinary records in pairs and row-14 transfers
in triples. It allows skipped records, arbitrary lock changes, lost
slots and repeated text writes at the room's warp column. Creating
a warp slot consumes a matching record. Incrementing the register
removes that live slot. The invariant counts activations even if a
later text write overwrites the register. A synthetic second record
permits two activations of the same slot, enough to select World 8
in the lookup. That example tests the abstraction only.

The ROM check above now includes the following local results.

* Starting at $C208 with A = $34 sets the selected ID and flag.
  Initialisation clears the state and calls $C26C. The dispatch
  for $34 reaches the RTS at $C2F0. With the flag set, $C211
  advances the byte cursor twice, modulo 256.
* Given the run index $34 − $14, the dispatch at $C88F reaches
  $B7A4. For arbitrary RAM and any of six slots this routine
  leaves the observed control, cursor, flag and ID unchanged if
  the lock is zero or the two Y bytes have a set bit in common.
  Otherwise it increments control and clears the flag and ID
  through the erase routine. The cursor is unchanged.
* The generated theorem `spawnHop` uses the invariant to supply
  the activation bound to the world-store proof. For 1-2,
  `WarpSpawn.threshold` supplies the same bound to the camera proof.

The individual dispatch checks supply the JSR return bytes and
check the final indirect jump operand separately. The additional
[spawn check](#which-records-can-create-a-trigger) executes the
nested calls and returns together. We still assume faithful parser
events, correct entry states, aligned records and no other source
of live warp slots or control changes. The 1-2 test below checks
those assumptions on specific plays. Coverage of every CPU
execution remains open.

### Reproducing the enemy trace

In a separate clean checkout of the pinned QuickNES revision, run

    nice ionice git apply --unidiff-zero /path/to/tools/quicknes-warp.patch
    nice ionice make --jobs=3

From the proof repository run

    nice ionice uv run --no-project tools/check_spawn.py \
      STOCK_CORE TRACED_CORE WORLD_ROM HAPPY_MOVIE MARU_MOVIE > /tmp/spawn.txt

The [instrumentation](../tools/quicknes-warp.patch) samples changes
before instructions while the enemy pointer is $A0D8. The trace
contains the previous and current PC, X, enemy cursor, live slot
mask, warp control and lock. The lock is recorded only on changes
to the cursor, mask or control. The [checker](../tools/check_spawn.py)
compares all 2 KiB of RAM at each frame boundary with a separate
stock replay. It rejects a missing erase, a duplicate activation,
a cursor rewind and a synthetic row-14 record at the spawn.

The first 67 streams above all reached the spawn before the edits.
For a second check, apply the same 16 masks to each movie for 45
ticks after tick 850. None of these 32 streams reached the spawn.
Repeating at tick 950 gave 32 more spawns. All 131 streams run from
power-on through tick 1,340. The 500,944 frame comparisons matched.
There were 209 room loads, including reloads after resets, and 99
spawns. All used slot 2 and fired exactly once. The spawn tick
ranged from 983 to 1,058. In HappyLee's unedited replay the flag
was set on tick 984 with cursor 42. The cursor reached 44 on that
tick. The increment and erase ran on tick 1,059. These related
traces test event order and give no estimate of glitch probability.

## Can the castle loop rewind the enemy cursor?

[WarpCursor](../Speedrun/WarpCursor.lean) gives the enemy parser a
wrapping byte offset. Each update reads the record at that offset.
The parser may rewind to zero and clear all live slots if the loop
check lets it through. A rewind preserves the activation count and
warp control. This would allow the same record to fire again.

The local Lean proof uses two properties of the World PRG.

* The row-13 decoder at $95D2 masks the object byte with $7F.
  Only $4B and $CB can increment the loop flag at $0745. Starting
  from the object pointers $AC37, $ACDA and $A9D0, none of the
  256 possible Y offsets in any window selects either byte. This
  includes misaligned offsets and bytes past the stream terminator.
  With the flag initially clear, the branch at $C0CF skips the
  loop code. World 4 needs this argument because it has castle loops.
* In World 1 even a nonzero flag is safe. The local theorem
  `noFirstLoop` executes the search at $C0CC. It either exits
  early or compares the zero-based world number against all eleven
  entries in reverse order. None is zero. The proof allows arbitrary
  column, page, height, player state and initial flag.

For the three rooms, the extracted enemy streams including the
terminator have 45, 46 and 1 bytes respectively. The checked
record advances below keep the cursor from wrapping. Lean projects
these runs into `WarpSpawn.Play`. The local theorem
`cursorHop` checks the world store for an active warp and bounds
activations by one. The 1-2 theorem `oneActivation` also recovers
the 2,816-pixel camera threshold. A control combines the castle
loop command at $A245 with a synthetic single warp record. The
relaxed World 4 model then permits two activations.

These results assume the indicated room pointers, a stable world
during the search and entry through the modelled routines. They do
not exclude stray RAM writes, other sources of enemy IDs, entry in
the middle of a routine or deviations from the skip path. The dirty flag
case is allowed only in World 1. In World 4 the usual area clear
must reset the flag and only the modelled commands may set it.

## Which records can create a trigger?

[WarpRecord](../Speedrun/WarpRecord.lean) runs three fragments on
the supplied cartridge. The terminator test at $C144 either reaches
$C150 or jumps to $C216. The skip routine at $C250 advances the
cursor by two or three bytes. For pairs, $C1F1 loads and masks the
second byte. A failed instruction check invalidates the certificate.

The local theorem `recordScan` checks every successive offset through
the terminator against the streams used by the room proof. At each
step `WarpCursor.project` carries the certificate for the remaining
suffix. A spawn requires a pair whose masked ID is $34. The proof
allows skipping such pairs, irrespective of the slot, difficulty or
page checks. The only candidates in the three rooms are at byte
offset 42 from $A0D8 and 40 from $A105. The stream at $9FFA is empty.

The skip check starts with the pointer and cursor set and other
RAM zero. For a potential trigger, [Trigger.reader](../Speedrun/Trigger.lean)
runs the spawn from $C1E5 up to the outer RTS at $C26B.
This includes the difficulty check, ID and live stores,
initialisation, jump table, stack operations and cursor update.
It checks all six slots, including slot 5 even though the earlier
slot guard would reject it. The cursor must advance from 42 to 44
or from 40 to 42 respectively. The world-store theorem uses this
reader for every consumption.
[Trigger.consume](../Speedrun/TriggerTrace.lean) proves that
when a trace reaches a candidate, the returned cursor gives
a valid successor for any chosen slot. With at most one trigger
record, the pre-spawn trace has no live trigger and no previous
activation.

The interpreter supplies the enemy pointer, cursor and saved slot
in RAM. A read of any other cell before a write fails the check.
At return, X must match the slot, the selected flag and ID must
be 1 and $34, and its state and the page-select byte must be zero.
The other slots' flags and IDs and the warp control byte must
remain unwritten. The Lean control `stallControl` reverses the
branch at $C213. The skip still advances by two but the spawn
fails certification, invalidating the reader at that record.

Separately, `exitCode` checks the cursor for arbitrary RAM and
all six slots at four branch endings. From $C19F after the page
store and $C784 after the group loop it advances by two. From
$C24D after the transfer it advances by three. At $C211 after
initialisation it advances by two for a nonzero flag and stalls
otherwise. All increments wrap at 256.

### Which path reaches each initialiser?

[EnemyHead](../Speedrun/EnemyHead.lean) follows the cartridge
instructions from $C144 up to the first exit in the table below.
It keeps constants for A, Y, zero and carry when available. It
allows either branch after unknown comparisons, including camera
checks, difficulty and the slot guard. It reads the fixed enemy
stream through ($E9),Y and treats other RAM reads except the
cursor as unknown. Stores must go to the parser scratch bytes,
enemy coordinates, page state or transfer destination. Unexpected
instructions, unrecognised writes, missing successors and paths
that exhaust the 96-step budget fail the certificate.

| First exit | Allowed effect | py65 cases |
| --- | --- | ---: |
| $C163 | Reject slot | 1,776 |
| $C216 | Fall back or stop on terminator | 3,764 |
| $C19F | Advance two for a page command | 160 |
| $C208 | Single enemy with a checked ID | 3,520 |
| $C71B | Group command, ordinary pair | 840 |
| $C24D | Three-byte transfer | 2,160 |
| $C25B | Rejected before the transfer exit | 0 |
| $C25E | Skip two | 2,180 |

The world-store proof now uses the checked reader for all three
rooms. A failed check gives a zero stride, which invalidates the
record proof even at the terminator. Checking all records in one
kernel reduction used over 18 GB before we stopped it. The proof
generator now splits at record boundaries. Lean checks each join
against the original stream, including the row, trigger bit and
next offset.

For every cursor in the projected trace, `headAt` proves that a
path exists and all such paths agree with the certified record
class. `EnemyHead.handoff` projects page, transfer and skip exits
into trace advances and identifies the applicable initialiser.
`headTrigger` joins the single-enemy exit for ID $34 to the full
spawn check and proves a two-byte advance in any slot.

### Does the CPU follow one of those paths?

[EnemyCPU](../Speedrun/EnemyCPU.lean) proves this for the
[6502 interpreter](../Speedrun/Selector.lean) from $C144 to the
first exit. Each instruction selects a successor listed by the
abstract step. If the abstract step has forgotten a flag, either
outcome is allowed and the concrete interpreter chooses one.
The proof keeps X fixed and restricts all stores to the scratch
bytes $06 and $07, coordinate arrays, page state and transfer
destination. This preserves the pointers, cursor, warp control,
enemy IDs and live flags throughout this segment.

The local ROM theorem `cpuHead` starts with any cursor in the
checked trace, its corresponding enemy pointer and X in 0 through
5. All other initial registers, flags and RAM are arbitrary.
It returns the interpreter state at a certified exit. If the exit
is $C208 and A is $34, the trigger check advances two bytes and
the resulting trace includes the new slot.

`Reaches.first` supplies an instruction count below 96. With that
many units of fuel, none of the eight exit tests succeeds. One
more unit permits the interpreter to test the first exit PC and
return the state there. Conversely,
[EnemyHead.observed](../Speedrun/EnemyExit.lean) takes the exit
and count from the interpreter alone and recovers a classified
path with that exact PC and CPU state. The count measures 6502 instructions.
Converting to cycles or frames would require a timing model.

The load check below establishes the pointer and initial cursor
at room setup. We still assume entry at $C144 and preservation
of the relevant fields between setup and the first parser call.
The proof stops before executing the exit instruction. The next
segments have their own checks and assumptions. The interpreter
omits interrupt timing, bus effects and the PPU. A proof that
the whole running game satisfies those assumptions remains open.

### Can stale RAM change the first record?

The [room setup proof](../tools/warp-load.lean.in) starts at $8FE4
with arbitrary RAM and registers except for the selected area at
$0750. It covers both values of bit 7. The pointers after the two
header bytes are as follows.

| Area | Object stream | Enemy stream |
| --- | --- | --- |
| $40 or $C0 | $AC37 | $A0D8 |
| $41 or $C1 | $ACDA | $A105 |
| $2F or $AF | $A9D0 | $9FFA |

* `startClear` checks the call to $90CC with Y equal to $4B.
  [ClearCPU](../Speedrun/ClearCPU.lean) proves by induction on Y and X
  that the 6502 interpreter reaches $90E6 after 11,587 instructions.
  `shortClear` verifies that this leaves the return unexecuted.
  With 11,588 instructions the interpreter accepts the return with
  X and Y equal to $FF, A zero, carry and negative set, and zero clear.
  The RAM agrees with [RoomClear](../Speedrun/RoomClear.lean) at
  every address. Its proof of `cleared` accounts for the indirect
  store writing over its own pointer.
  The loop zeroes $0000–$015F and $0200–$074B inclusive. In particular
  it clears all six live flags, cursor $0739, loop flag $0745 and
  warp control $06D6 while preserving $0750. `preparePair` checks
  that this holds through the page and timer setup to $902F.
* `headerPair` executes the pointer lookup at $9C22 and the header
  reads, including the nested call to $9C09. `loadedPair` joins
  this to the reset. `finishPair` checks that the remaining
  instructions from $9032 to the return at $9060 preserve the
  pointers and the fields above, for either difficulty branch.
* `loadedHead` applies `cpuHead` at cursor zero to any parser state
  that agrees on those fields with the completed load. Other RAM
  and registers can differ. The world and camera indices are free
  parameters of the initial trace.

The count measures instructions. Cycle timing and the conversion
to video frames remain separate. The interpreter models calls and
a separate data stack. We assume ordinary returns, no interrupts
during these fragments and no stack aliasing. Room selection and
execution between the return and parser entry remain separate
obligations.

Run `uv run tools/check_warp_load.py "$rom"` to compare py65 against
an independent prediction at $8FE9, $902F, $9032 and $9060. All 544 cases
matched on all 2,048 RAM bytes and the stack pointer at each stop.
The clear count, registers and status flags also matched.
The cases cross 34 areas, both high bits and eight deterministic
fixtures with dirty RAM. Four fixtures exercise the difficulty
threshold and wrap the task byte. The harness detected changes
to the clear length, stack boundary, type mask, pointer increment and final $FB
write at the predicted addresses. These are isolated CPU tests.
They do not establish which states a controller can reach.

For a separate negative check, override one lookup at a time
in the generated Lean definitions after the PRG digest check.
Lean rejected each modified declaration.

| Lookup | Change | Failed theorem |
| --- | --- | --- |
| `loadRom` at $8FE5 | Start Y at $38 | `clearCall` |
| `loadRom` at $90D9 | Clear $0160 too | `clearLoop` |
| `headerRom` at $9CAA | Advance by one | `headerPair` |
| `loadRom` at $905B and $905C | Redirect the store to $06D6 | `finishPair` |

### Can an ordinary spawn create another trigger?

[EnemyInit](../Speedrun/EnemyInit.lean) follows the single-enemy
path from $C208 to $C211 and the group loop from $C732 to $C784.
It allows either branch direction, any number of group iterations
and any of six slots at each indexed store. Lean checks the
instruction addresses against the supplied ROM. Calls include
both the subroutine and its continuation. At $C27F the model
follows the initialiser table for any of the six ordinary IDs
or $34. The room check `ordinaryIDs` verifies that the aligned
pairs contain only these IDs or group commands.

The generated theorem `ordinarySafe` gives two results.

* Neither path changes the enemy cursor, the enemy and object
  pointers, the warp control byte or the loop flag. The control
  `pointerControl` redirects a speed store to the enemy pointer
  and fails the certificate.
* If an ID is $34 afterwards, it was already $34 in that slot
  and its live flag is unchanged. This includes dormant IDs in
  empty slots. The group selection from $C71B stores 0, 2 or 6
  in $01, which survives all iterations. A single ID other than
  $34 can undergo the difficulty substitution without becoming
  $34. Both paths write the ID before setting the live flag.

The projection retains three data conditions on stores. The single
ID differs from $34, the group ID comes from $01 and the flag
store sees the new ID in the same slot. The local proofs
`memberCode` and `beforeFlag` check these code segments separately.
`ordinaryStep` combines a projected path with the exit code and
uses the observed cursor to extend a warp trace or leave it in
place. We still assume matched calls, slot bounds, normal
jump-table behaviour and that the register and RAM values agree
at joins between the checked code segments. Excluding writes from
unrelated routines remains open.

### Other ways of filling a slot

The two buffers behave differently. The following local results
are separate from the trace theorem.

* The queue at $06CD can activate a slot directly. For arbitrary
  RAM, `queueWrite` checks $972B through RTS. Even indexing beyond
  the three usual entries, none of the 256 bytes from $9720 is $34.
  The duplicate check can replace the value with zero. `queueEmpty`
  and `queueRead` check the branch at $C12F. A pending nonzero ID
  other than $34 activates the slot with a different ID and clears
  the queue. We still assume no stray writes to the queue.
* At $C216 the frenzy buffer $06CB can supply the ID. Even with an
  injected $34, `fallback` proves the slot flag and cursor unchanged
  up to the call to $C26C for any of six slots. The separate
  `dispatch34` check targets RTS. This relies on an empty slot at
  entry and the normal call and return sequence.

### Independent instruction checks

    nice ionice -c 3 lake build
    nice ionice -c 3 uv run --no-project tools/check_enemy_head.py WORLD_ROM
    nice ionice -c 3 uv run --no-project tools/check_enemy_records.py WORLD_ROM

[check_enemy_head.py](../tools/check_enemy_head.py) covers all 45
aligned offsets including the three terminators. At each, try all
six slots, page latches 0, 1 and 255, four binary difficulty
combinations and enemy distances −1, 0, 48 and 49 pixels from
the camera edge. For transfers try matching and mismatching
worlds. All 14,400 fixtures matched the branch and RAM predictions.
The set of 171 distinct tuples of pointer, cursor, exit and
applicable enemy ID was identical in py65 and the executable
Lean model.

The [concrete comparison](../tools/enemy-selector.lean.in) runs
the same 14,400 cases through `Selector.execute`. All matched
py65 on the first exit, instruction count (5 through 70), A,
Y, carry, zero, negative and 34 RAM cells. Nine controls change
one of the five register or flag values, the cursor, the count
by one in either direction, or the exit from $C24D to $C25B.
The last control adds the intervening JMP to the count, so the
registers still match but the first-exit check fails. All nine
were rejected. These isolated CPU fixtures do not establish
controller reachability.

Three controls change the first transfer of 1-2. Altering a row
comparison sent it to $C25B behind the camera or $C208 in range.
Redirecting a page increment changed the cursor from 6 to 7.
Both py65 and the Lean check `headControls` detected all three.

[check_enemy_records.py](../tools/check_enemy_records.py) exercises
502 records and 34 terminators in py65. It finds the same two
candidate offsets across the entire catalogue. All 50 transfers
advance by three in each of eight worlds. The 46 page commands
advance by two on the page-setting branch. On all 452 pairs the
post-initialisation branch advances by two for flag one and stalls
for flag zero. The test enters each branch directly, even for pairs
that would take a different branch in normal play.

For both real trigger records, use each slot and each primary
difficulty byte with its complement as the secondary byte. Enter
once at $C1E5 and once at $C1F1 per case. All 6,144 executions
set just the selected slot, advanced by two, restored X and the
stack pointer and preserved warp control. These paired inputs
cover each byte separately. A synthetic hard-mode-only record
suppressed the spawn for secondary byte zero alone in 256 trials.

For the 35 other pairs in the two underground rooms, start at
$C1E5 with each vacant slot, all 32 occupancy masks of the other
slots and both binary values of each difficulty byte. Keep a live
trigger in the first occupied slot when there is one. Pair each
fixture with vacant IDs of $FF and $34. This includes synthetic
row-F and slot-5 paths after the earlier guards.

All 26,880 pairs agreed on the allocations. There were 28 pairs
with none, 21,924 with one, 3,920 with two and 1,008 with three.
All 53,760 calls advanced by two and preserved both pointers and
warp control. The test checks all six IDs and flags at return.
It detects four mutations that overwrite the enemy pointer,
select $34 in a group, leave a stale ID or shorten the group skip.

Five further mutations altering the skip width, slot guard, ID mask,
vine fallback and post-initialisation branch are all detected.
Reversing the branch left the cursor at 42 with the trigger live.

The test also tries all 256 queue indices with and
without duplicates and all 256 queued values in all six slots.
Injecting $34 into the queue activates a slot. Injecting it into
the frenzy buffer preserves the flag through return for both
initial flag values in slot zero.


    nice ionice uv run tools/check_loop.py WORLD_ROM > /tmp/loop-prg.txt

[check_loop.py](../tools/check_loop.py) uses py65 to exercise all
256 offsets at each of the three object pointers and at the World 4
castle pointer. Use World 4, column zero, page five and a failing
height to make any loop visible. The enemy cursor stayed at 44 for
all 768 warp-room cases. Castle offsets 51 and 95 reset it to zero.
As a second control, try all 255 nonzero initial flags with a normal
object byte. Every World 1 trial preserved the cursor, and every
World 4 trial rewound it. These are isolated routine inputs, not
claims of controller reachability.
