# Progress: 2026-11-13 night

Rung 2, `lj_U`. Started 19:57.


- f86f406 Loop functions (`Loop.range`, `Loop.rangeU64`) and the lemmas `sum_to_loop`, `filtered_sum_to_bounds`, `accumulator_thread`, `range_eq_rangeU64`.
- 5444c6c SPEC rung 2 proposals: total loads with bounds proven at lowering, preconditions as a `plato_restrict` proof argument, LLVM loops (phis, branches, loads), `runNative`. Reviewed by a subagent.
- 3aeaec6 `lj_U` to stage 11: `sumToLoop` simproc, `hoist_invariant` conv, `let_intro` names explicit arguments only, rounding scopes as dependent tuples (an array's type can mention `N`).
- 194f50b `plato_fold` through `Loop.range` and kept index lets; `lj_U` is all float at stage 12, the same operations as Rust's `lj_u`.
- c2d5dce `discharge_bounds`: substitutes `let` equations, adds `c * a + c ≤ c * b` for each product with a bounded index, then `omega`.
- f26cbfb `fn_to_mem` (conv): `x.get k` becomes `mem.readF64 (off + 8 * k)` with `mem := Mem.pack [σ.1, ε.1, pos.1]`, walking loops with their bounds in context. `lj_U` to stage 13. Decision: `layout_static` is folded into `fn_to_mem` (offset = size of the arrays before), and `plato_start` now beta-reduces.
- 64881d6 `nat_to_u64` (conv): `let n := N.toUInt64`, `Loop.rangeU64`, `UInt64` index arithmetic and `mem.loadF64`, each sum and product proven below `2^64`. `lj_U` to stage 14. Decision: the precondition is written `16 * (N * N) + 24 * N < 2 ^ 64` so `N * N` is one atom for `omega`; `discharge_bounds` also looks for products in hypotheses.
- b29d41e `lower_loop`, `lower_load`: the translator rewritten as two passes (emit the function, then build its proof term for the kernel). Loops become header blocks with `phi`s, proven once by `exec_loop`; loads are proven in bounds from the loop facts. `lj_U` compiles to LLVM (s15) and runs natively through `plato_native`. Decisions: frame-free loops (each header carries every live value as a `phi`, loops only in tail position); `let` values are lowered where they are bound; the entry point takes a third argument `mem`, empty for functions without a buffer.
- affc103 Bench drivers for `lj_U`: a Lean executable that runs `lj_U_compiled` on the bench input, and a `plato` mode in the Rust binary. n=2000: Plato 2.7 ms against Rust 4.2 ms, bit for bit equal.
- Rust `lj_u` baseline rewritten over row slices and `zip`, so its inner loop has no bounds checks (Plato's loads are proven in bounds, so the checked baseline was not hand-optimized). Same operations, still bit for bit. `lj_U` ratio 0.63 → 1.01.
