# Super Mario Bros. TAS optimality

**Lean proves a global minimum of 17,865 frames from power-on to
axe contact in the current World NTSC movement model.** Every tie
uses Worlds 1 → 4 → 8. The main theorem is
[`Speedrun.Warps.AnyPercent.optimal`](Speedrun/AnyPercent.lean).
Run `lake build` with the pinned toolchain.

This is conditional on the route, geometry, movement and timing
assumptions. The main open problem is proving that every legal
cartridge execution is covered, including other glitches and
hardware inputs. The European PAL Rev A publication remains a
separate target.

A [475-tick warp room](notes/four-two.md#replaying-the-475-tick-warp-room)
saves one movement tick over HappyLee in 4-2. Two power-on QuickNES
movies use this route and tie the 17,865-frame axe time. The frame
rule absorbs the saving. The repository includes the controller
edits and Lean witnesses for both rooms. Three more
[power-on ties](notes/landing-resets.md#three-alternative-full-game-ties)
gain up to 1/8 pixel by changing landing inputs and spend the
gain before a later collision. The [split proof](notes/warps.md#which-splits-are-forced-on-a-tie)
fixes all eight stage times on ties under the direct-route
assumptions, while allowing different movement times within a
frame rule. The [recorded-contact proof](notes/warps.md#which-contacts-does-the-run-actually-need-to-explain)
keeps the same minimum and splits while requiring a collision
explanation only for the impact recorded in an early 4-2 run.
The [first-wall proof](notes/warps.md#how-can-one-check-cover-every-early-clock)
rules out an early 4-2 shortcut at pixels 466–468 under local
approach, recovery and collision assumptions. It covers both
release ticks 212 and 213. For tick 213,
[one selected movement call](notes/warps.md#which-calls-matter-at-release-tick-213)
rules out an entire family of synthetic shortcuts.
[Linked ROM calls](notes/warps.md#can-we-derive-the-whole-recovery-trace)
can supply the whole recovery trace, even with a stale saved speed
at the wall. A [right-wall reset](notes/warps.md#can-a-wall-reset-leave-net-forward-progress)
can still leave forward progress. Lean rules out such resets on
the first 20 moves of a sufficiently fast recovery.
[The linked replay proof](notes/warps.md#from-a-controller-state-to-a-recorded-wall-event)
now follows scrolling, sprite writes and background collision
through the wall handler. It derives the first six moves after
impact from the replay. The background path identifies the foot
or side probe and its column for advancing pushes. The proof
derives the local tiles from a renderer history and bounds
[deep floor landings](notes/warps.md#can-the-floor-push-mario-before-pixel-468).
The [dry launch proof](notes/warps.md#can-an-ordinary-jump-reach-the-deep-landing)
rules out a six-pixel floor crossing on a linked free flight.
For a five-pixel crossing from floor height, the
[preceding probe](notes/warps.md#can-the-previous-landing-be-skipped)
rules out the push if the floor cannot reappear between calls.
The [write audit](notes/warps.md#can-code-refill-an-empty-floor-cell)
covers unlimited absolute writes under documented control flow
and several indirect tile edits.
The replay still assumes a renderer history, unclamped scrolling,
probe evidence and links across omitted code.

For [last-input timing](notes/last-input.md), Lean proves a minimum
of 17,844 QuickNES frames (FM2 row 17,846) under additional final
jump and enemy assumptions. The prior N1 candidate attains this
time in replay and reaches the axe one frame later than HappyLee.

[NTSC movie](https://tasvideos.org/1715M) · [PAL movie](https://tasvideos.org/6622M)

The [combined ROM proof](notes/warps.md#deriving-world-order-from-writes-to-075f)
derives the finishing route from a [scan of world-byte writes](notes/warps.md#which-instructions-can-change-the-world-bytes) and
joins it to the castle and final collision checks. It allows
[continues and player swaps](notes/warps.md#can-a-continue-or-a-player-swap-skip-worlds)
assuming the timing bounds hold for the retained route. A
[checkpoint restart](notes/warps.md#can-a-checkpoint-save-time)
adds at least 13 frames to the direct-route lower bound under
the fall, timer and distance assumptions. The separate
[chronological proof](notes/warps.md#charging-time-across-player-changes)
charges each player for individual episodes. Under those local
assumptions every different finishing order takes at least
18,372 frames. The [late-stage parser proof](notes/warps.md#can-we-skip-every-bonus-pipe-and-water-stage-in-worlds-5-to-7)
retains that bound even with the first two stages of Worlds 5,
6 and 7 free. With [weaker assumptions in 8-4](notes/warps.md#how-little-of-8-4-do-we-need-to-rule-out-detours),
other orders still take at least 17,875 frames. This allows maze
bypasses and charges only camera progress, transfers and the final
run in the castle. The [raised pipe proof](notes/world84.md#drawing-the-raised-pipe)
checks both minima with the 8-4 tile and collision requirements
on every direct climb. Run
`uv run --no-project tools/prove_global.py "$rom"` after the build.
For just the world stores, [4-2 contact proofs and tie splits](notes/warps.md#which-splits-are-forced-on-a-tie),
add `--contact-only`. Lean checks these against one locally generated
NTSC program image. Projecting arbitrary play into the model remains
an assumption.

The [startup and entry proof](notes/intro.md) derives frame 194
for first control and the 542-frame underground intros.
The [world-order proof](notes/warps.md) rules out detours even
with a free 8-4. The [1-2 parser proof](notes/warp-gate.md) derives
the 2,816-pixel threshold for enabling World 4. The surviving
order costs at least 15,221 frames
to 8-4 control under stronger assumptions. Key conditions include
the [1-2 wall clip and scroll freeze](notes/wall.md),
[4-2 camera offset and roof descent](notes/four-two.md) and
[8-2 enemy and contact rules](notes/rebound.md).
The [castle route proof](notes/world84.md) requires another 2,644
frames and forces the five-room sequence for a tie. It allows wrong
pipes, [other raised-room entrances](notes/world84.md#alternatives-to-clipping-the-raised-pipe),
the later water pipe and walking past both early loops.
The [third-loop proof](notes/world84.md#what-would-it-take-to-skip-the-third-loop)
requires a rewind opportunity on just one of three parser tasks.
Synthetic enemy allocations can bypass it in QuickNES. Whether
legal inputs can do so remains open.
The [raised-pipe climb](notes/world84.md#running-on-the-raised-pipe)
allows running on the pipe after an input edit broke the earlier
walking-speed assumption. The [final landing argument](notes/world84.md#can-mario-land-at-running-speed-on-tick-20)
checks the right foot, vertical speed and Down input branches.
The [local ROM check](notes/world84.md#local-code-and-replay-checks)
reproves both global timing results using the castle parser and
transfer projections from the supplied PRG. The
[final collision proof](notes/last-input.md#collision-check-from-the-supplied-rom)
checks both possible counter parities on the critical jump.
It derives the enemy’s walking range from the
[route deadline, timer phase and ROM random-number loop](notes/last-input.md#why-the-earliest-schedule-selects-range-17)
under additional timing assumptions. One version derives the
8-4 entry phase from the [eight interval costs](Speedrun/LegClock.lean).
The witnesses are projections. QuickNES separately replays the
published NTSC movie to the same axe frame.

Lean proves [frame 1942 optimal for two modelled NTSC 1-1
routes](notes/normal-route.md). The proof combines an opening bound,
bonus platform crossing, pole approach, castle walk and exit clock.
The pipe case includes both immediate grabs and ordinary flag slides.
QuickNES matches the projected witness. The main open issue is coverage.
The level theorem does not yet apply to all emulator paths.

The existing smb1-tas investigation reports a 368-step witness to the
bonus-room pipe and a dry 367-step search in its enemy-aware room model
(F124). It excludes the mushroom branch, and its fidelity evidence
includes sampled comparisons to emulator traces. Reproducing the
certificate and proving that concrete transitions are covered by the
model are separate obligations. The pipe-entry result is one component
of the 1-1 milestone.
[Investigation ledger](https://github.com/mrwatts88/smb1-tas/blob/main/docs/facts.md)

Run `lake build` with the pinned Lean toolchain. The starting theorem
`Speedrun.replay_optimal` combines a replay, a simulation relation and a
potential that drops at most one per tick. The simulation premise must
cover every legal input and preserve elapsed time. Choosing a frame for
the tick requires a bound on what controller activity within that frame
can do.

A simpler equal-time route can furnish the World 1-1 witness. Under a
fixed clock offset, `Speedrun.beats_exitTick_iff` reduces a strictly
earlier exit to readiness by the previous boundary. One can rule out
that deadline, then replay whichever route reaches the target bucket.
The RAM definition of readiness and its clock offset are still to be
established. The full-game comparison also needs to retain differences
between states at entry to 1-2 whenever they can affect later splits.

`Speedrun.NES.poll_constant` shows that one idealised two-port poll with a
single common latch and eight clean reads per port is covered by a
constant pair of button masks. SMB1's NMI calls a routine with that
strobe and read structure. A whole-frame refinement must establish that
all relevant ROM execution obeys those assumptions, including what
happens on lag frames.
[Annotated disassembly](https://www.6502disassembly.com/nes-smb/SuperMarioBros.html)

The [replay harness](tools/README.md) identifies a concrete alternate
witness. Maru's route reaches the same World 1-2 transition frame in
QuickNES using zero opposing-direction inputs through the split. The
two replays have different game frame bytes at the transition.
[The pipe search notes](notes/pipe-search.md) record the independent
367-step reproduction and its remaining proof obligations.

Both supplied ROMs replay through the 8-4 axe and have a projected
World 1-1 exit deadline. See
[ROM scope and timing](notes/rom-scope.md) for the category comparison
and [exit deadline](notes/world11-exit.md) for the verified NTSC clock.
