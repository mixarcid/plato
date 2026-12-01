# Review: 2026-11-30 night

## Done

- **Rung 4a is not finished.** The trajectory compiles from the spec to a float program, stage s15, with a complete certificate: 2 `Limit` uses, 5 Round64 uses of its own, and `lj_F`'s 27. It stops before memory and LLVM, because those steps need your approval (see item 1 below).
- **s15 does the same float operations as the Rust baseline.** Per step it checks distinctness, computes `r := lj_F.s19 …` (the compiled force), then for each component `v := u[k] + dt*(r[k] - u[k])` and `x[k] + dt*v`. See [newton_forward.lean](../../examples/newton_forward.lean).
- **New pieces:**
  - `plato_limit` and the `Limit` rule;
  - `grid_solution` (the discrete solution exists and is the iterated symplectic Euler step);
  - `iterate_guard`;
  - `flat_euler` / `update_loop`;
  - the fused float lemma `u + d * ofReal (a - u) = u + d * (a - u)`, exact as bit patterns;
  - `plato_use` (reuse another function's compiled chain, `Cert.map` into the caller's context);
  - `inline_let`;
  - the fold extended to pairs, `if`, flags, and an opaque force `let`.
- **Two subagent design reviews.** Their findings are adopted and folded into [SPEC Time stepping](../../docs/SPEC.md#time-stepping).

## Needs review

1. **Approvals needed to finish 4a.** These are trusted-base or glue additions, so I stopped here:
   - LLVM: a `Bool` in a loop state, a conditional, and a float comparison for the guard. The distinctness guard compares `toReal` values. `fcmp oeq` matches that only for finite inputs, since inf and NaN read as 0. So the guard needs either a finiteness precondition on `pos`/`vel`, or a bitwise canonical comparison.
   - The runtime's `callWrite` with several written buffers (`x`, `u`, and the force scratch).
   - Inlining `lj_F.s19`'s Base body into the time loop needs a buffer-size invariant, since `ofBuf` re-wraps the position buffer. The alternative is an LLVM `call`, which would be another trusted-base addition. I recommend inlining with the size as a loop invariant.
2. **`Limit` relates the operator, not the Prop** ([progress](progress.md), 26cf60c, f0d918d). A relation on `Prop` would be vacuous, since any two propositions are related by some `Tendsto` statement. The rule now says `HasLim0 ↦ (E h = L)` or `E (-h) = L`, with `h > 0`. This reformulates the rule you approved; please confirm. The scope is the subtype `{h : ℝ // 0 < h}` (6202a53).
3. **How the force is reused** ([progress](progress.md), e6563ae, 715ae9e, 9ac52dc):
   - The force is not rounded with Round64. It stays an opaque real `let` through the fold, and the rounding around it unfolds to `ofReal`, which is its definition, so the step is exact.
   - `plato_use` then swaps in `lj_F.s19`.
   - The proven fused lemma removes the `ofReal`. `ofReal ∘ toReal ≠ id` because of -0, but the lemma holds anyway.
   - Result: no extra `+0.0`, and bit-for-bit agreement with Rust is expected.
4. **Distinctness guard** (26cf60c, 105a540). The loop carries a flag. Once two particles coincide, it stops stepping and returns `ok = false`, which claims nothing. The compiled function returns `(ok, x, u)`. The check is O(N²) per step, which Rust doesn't do; measure it against the 10% target once it lowers.
5. **Smaller decisions:**
   - `solve_recurrence` was dropped in favour of the single lemma `grid_solution`.
   - `plato_use` binds the callee's result with a `let` before the enclosing `let`.
   - `inline_let` works only on `let`s nested inside a stage's body, not on top-level ones.
   - The `opaque` handling in the fold is limited to vector-typed `let`s.

## Benchmarks

No change beyond noise. `lj_pair_U` is 1.07 (2.5 ns vs 2.3 ns; it was 1.01), `lj_U` 0.99, `lj_F` 1.02, all bit for bit. The trajectory does not compile yet.

## Next

- With your approvals: Base and LLVM support for the guard (`Bool` state, conditional, comparison), and `callWrite` with several buffers.
- Then:
  - extend `fn_to_mem` and `nat_to_u64` to the time loop (pairs under `dite`, the opaque call's array argument);
  - inline `lj_F.s19`;
  - `reuse_buffer` for the force;
  - lower, benchmark against Rust, and write `docs/TRACE_newton_forward.md`.
