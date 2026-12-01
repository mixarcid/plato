# Progress: 2026-11-30 night

Rung 4 design discussion with the user, then autonomous work on rung 4a.

- Decision (user): `NewtonForward` restated with `HasDerivAt` (positions and velocities), no `ContDiff`; spec-only functions are `Classical.epsilon P`, no `Nonempty` argument. `Limit dt` acts on "E h tends to L" statements, giving `E dt = L` (or `E (-dt) = L`). Changes the SPEC decision on `Limit dt` and `lj.lean`.
- Decision (user): symplectic Euler (forward difference for the velocity, backward for the position); Verlet later.
- Decision (user): the step reuses rung 3's chain: `use_compiled` puts `lj_F_compiled.cert` in the trajectory's context.
- Decision (user): the force buffer is a reused scratch buffer (`reuse_buffer`), allocated once by the wrapper; no malloc.
- Decision (user): rung 4 split into 4a (trajectory) and 4b (IO harness).
