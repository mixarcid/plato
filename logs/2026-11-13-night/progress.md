# Progress: 2026-11-13 night

Rung 2, `lj_U`. Started 19:57.


- f86f406 Loop functions (`Loop.range`, `Loop.rangeU64`) and the lemmas `sum_to_loop`, `filtered_sum_to_bounds`, `accumulator_thread`, `range_eq_rangeU64`.
- 5444c6c SPEC rung 2 proposals: total loads with bounds proven at lowering, preconditions as a `plato_restrict` proof argument, LLVM loops (phis, branches, loads), `runNative`. Reviewed by a subagent.
- 3aeaec6 `lj_U` to stage 11: `sumToLoop` simproc, `hoist_invariant` conv, `let_intro` names explicit arguments only, rounding scopes as dependent tuples (an array's type can mention `N`).
- 194f50b `plato_fold` through `Loop.range` and kept index lets; `lj_U` is all float at stage 12, the same operations as Rust's `lj_u`.
- c2d5dce `discharge_bounds`: substitutes `let` equations, adds `c * a + c ≤ c * b` for each product with a bounded index, then `omega`.
- f26cbfb `fn_to_mem` (conv): `x.get k` becomes `mem.readF64 (off + 8 * k)` with `mem := Mem.pack [σ.1, ε.1, pos.1]`, walking loops with their bounds in context. `lj_U` to stage 13. Decision: `layout_static` is folded into `fn_to_mem` (offset = size of the arrays before), and `plato_start` now beta-reduces.
