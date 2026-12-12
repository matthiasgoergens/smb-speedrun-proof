# Super Mario Bros. TAS optimality

The cross-region target is HappyLee's European PAL Rev A **warps**
publication. The supplied World NTSC ROM and HappyLee's NTSC publication
provide a second regional target. The proof must fix the start, finish, legal
input timing and clock before comparing runs. World 1-1 is the first
milestone, including both the pipe and surface routes and transition to
1-2. A bound from a fixed initial state of 1-1 only applies to that state.
[PAL movie](https://tasvideos.org/6622M) · [NTSC movie](https://tasvideos.org/1715M)

[Full-run route proof](notes/warps.md) for the World NTSC ROM.
Lean rules out all other world orders in two relaxed models. Even
granting a free 8-4, a detour takes at least 18,187 frames against
17,865 to axe contact. On 1 → 4 → 8 the more detailed movement
and clock model leaves three possible sources of an improvement,
in 1-2, 4-2 and 8-4. The [8-2 rebound proof](notes/rebound.md)
rejects the earlier 17,844-frame projection under explicit enemy
and contact assumptions. The [1-2 turnaround bound](notes/warps.md#the-1-2-turnaround)
rules out an earlier bus from both sampled post-wall checkpoints.
Adding that checkpoint condition and the [4-2 movement assumptions](notes/four-two.md)
reduces any improvement to finishing 8-4 in at most 2,643 ticks.
Coverage of alternative clips, warp approaches and full time
optimality remain open.

Lean proves [frame 1942 optimal for two modelled NTSC 1-1
routes](notes/normal-route.md). The proof combines an opening bound,
bonus platform crossing, pole approach, castle walk and exit clock.
The pipe case includes both immediate grabs and ordinary flag slides.
QuickNES matches the projected witness. The main open issue is coverage.
The theorem does not yet apply to all emulator paths or the full game.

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
