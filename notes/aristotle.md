# Independent checks of horizontal acceleration

The first [Aristotle project](https://aristotle.harmonic.fun/projects/54ee306c-71f4-4e53-acce-0d67f82d0967)
received a standalone Friction.lean with the definitions needed for
`Speedrun.NES.Velocity.adjust_exact`. Its prompt was

> Prove or disprove Velocity.adjust_exact in Friction.lean. Preserve
> definitions and theorem statement. Use only Lean Std, no new axioms
> or native_decide. Aim for small reusable arithmetic lemmas separating
> carry, signed compare and clamp.

The service returned COMPLETE with a message saying Lean projects
were unsupported. No proof was returned. The local Lean proof in
[Speedrun/Friction.lean](../Speedrun/Friction.lean) uses omega to
reduce byte arithmetic to a signed update with directional clipping.
It supplies both the regional speed invariant and the acceleration
bound for the pipe approach.

A second [Aristotle project](https://aristotle.harmonic.fun/projects/64904b8e-9f8b-4e9b-8819-7390576fb842)
received only [velocity.c](../tools/velocity.c). Its prompt was

> Verify all assertions in velocity.c for all arguments, including
> both directions. Prove or disprove exact agreement of byte operations
> with the signed arithmetic and bounds. Keep assertions and input
> domain unchanged. Report any counterexample with concrete inputs.

This is an independent translation of the adjustment step, with
only the active direction's limit supplied. The Lean proof has no
dependency on the C code or the verification service.

Aristotle reported both the assertion contract and the signed-byte
helper proved for all type-correct arguments. The downloaded
`velocity.c` matches the submitted source byte for byte. The archive
includes partial-correctness statements in `Spec/Velocity.lean`.
`Spec/BUILD.md` explicitly says the proofs are omitted. Building the
statements cannot recheck the result, so the service report carries
no weight in the local Lean proof.

I separately checked every combination passing the early guards on
Clang 23.1.5 with assertions and the undefined-behaviour sanitiser.
Both directions completed 1,220,542,464 calls apiece, covering 97
signed speeds, 48 limits, 1,024 adders and 256 force bytes. A negative
control changing the carry test from `f > 255` to `f > 256` failed
the first assertion.

```sh
nice ionice clang -O2 -Wall -Wextra -Werror -UNDEBUG \
  -fsanitize=undefined -fno-sanitize-recover=all \
  tools/velocity.c tools/check_velocity.c -o /tmp/smb-verify-velocity
nice ionice /tmp/smb-verify-velocity
```

## SystemVerilog

[Project c7cd2955](https://aristotle.harmonic.fun/projects/c7cd2955-6370-446f-9f9c-49e95a46ba24)
received [movement.sv](../tools/movement.sv) and its file lists.
The prompt was

> Prove or disprove all three combinational assertions in movement.sv
> for all inputs. Keep the module and guards unchanged. Check
> nonvacuity for both add and subtract including clamping and page
> crossing.

The module connects the friction and position carry chains. For a
signed speed from −48 to 48 and a directional cap of magnitude 1 to
48, it checks all 10-bit acceleration amounts, all fractional bytes
and all 24-bit positions. It models the data path only. Instruction
fetch, scheduling, other RAM writes and interrupts are outside it.

The independent local SAT check passed on Yosys 0.55 (60f126cd0).
Removing the fractional carry into the pixel addition gave a failing
case at position 0x03fff0, speed and force zero, amount 1023, adding
with cap 3. The mutant yields 0x03ff20 instead of 0x040020.

```sh
nice ionice uv run --no-project --with yowasp-yosys==0.55.0.0.post944 yowasp-yosys \
  -p 'read_verilog -sv -formal tools/movement.sv; prep -top movement; chformal -lower; sat -verify -prove-asserts -show-inputs'
```

The service returned `COMPLETE_WITH_ERRORS`. Its importer skipped
the three assertions because of `$signed` in the guard. It reported
proofs of three manually translated properties and four coverage
cases. The downloaded RTL matched the submission byte for byte.
The archive supplies statements in `Spec/Property.lean` without
replayable proofs. The seven reported successes therefore do not
certify the original assertions locally.

[Local bit-vector check](../tools/movement.lean) transcribes both
sides separately. Run `nice ionice lake env lean tools/movement.lean`.
The three equalities are packed together. Four examples exercise
page crossing with and without clipping in each direction. Removing
the carry into the pixel byte produced counterexamples in both
directions. This check trusts the manual translation and Lean's
native certificate checker, visible in the axiom report. It is
independent of the route theorem and outside its imports.
