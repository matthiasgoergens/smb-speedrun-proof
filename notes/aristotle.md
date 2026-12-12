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
