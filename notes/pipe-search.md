# Reproducing the World 1-1 bonus-pipe search

The search unit is one run of the pinned enemy-aware model from its
fixed opening control state. The outcome is whether it can enter the
bonus pipe by play step 367, one step earlier than its reference path.
The positive control replays all 368 reference steps in the same
model. This is a deterministic comparison of two search horizons.
Runtime depends on the machine and is outside the comparison.

Use [smb1-tas](https://github.com/mrwatts88/smb1-tas) at
`f64848d9a9419161930ef735e66d3024da7722ac` and
[MrWint/smb-opt](https://github.com/MrWint/smb-opt) at
`daa44287bc9ccab7e85b430e80bf7dff77542542`, checked out at
`third_party/smb-opt` within smb1-tas. Apply
`../../tools/smb-opt-modes.patch` from the engine directory.

On a modern Rust nightly remove the obsolete `fixed_size_array`
feature gate in `src/main.rs`. In `src/state.rs` remove its
`FixedSizeArray` import, replace the `FixedSizeArray<u8>` bound with
`AsRef<[u8]> + AsMut<[u8]>` and change the corresponding buffer
accessors from `as_slice/as_mut_slice` to `as_ref/as_mut`. Build with
`cargo +nightly build --release` in the engine directory.

Run these commands from the smb1-tas directory.

```sh
nice ionice uv run --no-project python tools/fm2_to_inputs.py \
  data/wr/happylee-supermariobros,warped.fm2 data/wr/wr_inputs.bin
nice ionice third_party/smb-opt/target/release/smb-opt bfscx W11Room1E \
  data/wr/wr_inputs.bin 196 0 367 --enemies 0 --threads 2 --check-path 368
```

Observed unique-state counts for layers 0 through 21 were
`1, 1, 1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 0`.
At layer 21 all 576 children fell outside the bound. The reference audit
reported zero bound violations, then the goal
`StateChangeVerticalPipe(57, 7)` at step 368 at x `0x39410`.

This checks the behaviour of the Rust search within the chosen model.
The input list consists of every subset of A, B, Left and Right.
Pipe entry is modelled as an event after positioning the feet, with no
Down requirement in that step. Applying the exclusion to cartridge play
requires proof of input coverage, compressed-key fidelity and
admissibility of the horizontal bound, including when projecting states
outside the search model. The Rust run uses a pruning rule and does not
itself supply a Lean certificate.

`Speedrun.World11.atBonusPipe_iff` checks the interval arithmetic for
the two foot offsets in the model. `Speedrun.checkPrunedLayers_sound`
checks the search argument once the layer data, executable successor
function and a consistent lower-bound potential are supplied.

## A checked bound from rest

`control_pipe_bound` excludes arrivals before step 360 in a relaxed
NTSC model. The QuickNES reference at post-frame 194 has page 0,
pixel 40, fraction 0, speed 0 and force (`$0705`) 0. The proof uses
these opening conditions and no later replay states.

The packed velocity is 256 times signed speed plus fractional force.
An NTSC friction update can add at most 456 to the positive part
of that velocity. The proof allows the largest turning acceleration
on every tick, any table row, arbitrary changes of the masked input,
skipping friction and resetting speed to zero with any force byte.
The displacement allowance covers stalling, normal integration and
a one-pixel forward correction at nonpositive speed. It assumes no
additional forward movement or velocity writes outside these bounds.

By tick 22, position is at most 18,368 subpixels. Each later tick
adds at most 640. Tick 359 can therefore reach at most 234,048,
short of the first pipe coordinate 234,496. The gap to the 368-step
reference remains eight ticks. To narrow it we need constraints on
which acceleration and collision choices are available together.

For the surface route, `control_surface_bound` uses the same argument
to require at least 1,257 movement ticks and an arm frame of at least
1831 under the [countdown assumptions](surface-bound.md). Both
results need a proof that ROM execution projects to `Control`.
