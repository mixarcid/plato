# Review: 2026-11-13 night

## Done

- **Rung 2 is finished.** `lj_U` compiles from the spec through 15 stages to an LLVM function with two nested loops. It runs natively through `plato_native lj_U_compiled := lj_U.s15`, matches the Rust baseline's speed and agrees with it bit for bit. The certificate uses only `propext`, `Classical.choice` and `Quot.sound`. See [TRACE_lj_U.md](../../docs/TRACE_lj_U.md).
- New transformations: `sum_to_loop`, `accumulator_thread`, `let_intro` (CSE), `hoist_invariant`, `fn_to_mem`, `nat_to_u64`, `discharge_bounds`, `lower_loop` and `lower_load`. Rounding and folding now work under loop binders.
- The LLVM translator was rewritten in two passes. Pass 1 emits the function. Pass 2 builds its proof term directly, and the kernel checks it. Each loop is proven by one lemma, `exec_loop`, which is proven by induction.
- Bench drivers for `lj_U` (Lean executable plus Rust `plato` mode). The Rust `lj_u` baseline no longer does bounds checks.

## Needs review

1. **Rust baseline changed** ([progress](progress.md)): `lj_u` now iterates over row slices with `zip`, so its inner loop has no bounds checks. With checks, Plato looked 37% faster, which was unfair, since Plato's loads are proven in bounds. The operations are the same and still bit for bit.
2. **Runtime convention** ([progress](progress.md), SPEC "The LLVM side"): the entry point is `void NAME_entry(ptr args, ptr ret, ptr mem)`. Scalar arguments arrive in `args`, and the one packed buffer arrives in `mem`; a function without a buffer gets an empty one. The trusted glue changed accordingly.
3. **Precondition** ([progress](progress.md)): `plato_restrict` takes `16 * (N * N) + 24 * N < 2 ^ 64` as a proof argument, so `lj_U_compiled` needs a proof that the bound holds. It is written with `N * N` as one atom, so `omega` can use it.
4. **Frame-free loop lowering** ([progress](progress.md), SPEC "The lowering proof"): each loop header carries as `phi`s every value the body or the continuation reads, and loops appear only in tail position. The proofs stay simple, and the printed LLVM has redundant `phi`s, which LLVM's optimizer removes. Loops that are not in tail position (rung 3 likely needs them) will need a change here.
5. **Total loads**: `Mem.loadF64` returns a value even out of bounds. The bounds are proven when lowering, where an LLVM load would otherwise get stuck.
6. **Stage order**: `restrict` to float arrays comes before `sum_to_loop`, so the loops are already over array indices.
7. **Smaller decisions** ([progress](progress.md)):
   - `layout_static` is folded into `fn_to_mem`;
   - `let_intro` names only explicit arguments;
   - rounding scopes are dependent tuples;
   - `let` values are lowered where they are bound;
   - `lower_load_store` is split into `lower_load` (now) and `lower_store` (rung 3).

## Benchmarks

| Target | Plato | Rust | Ratio | Results |
|---|---|---|---|---|
| `lj_pair_U` | 2.3 ns | 2.2 ns | 1.05 | bit for bit |
| `lj_U` (n=2000) | 2.74 ms | 2.64 ms | 1.04 | bit for bit |

`lj_U` is new. Its runs vary between 1.01 and 1.04 on this machine.

## Next

Rung 3, forces:
- stores and an output buffer (`lower_store`, `fn_to_mem` for written arrays);
- the gradient of `lj_U` as a spec, turned into a loop;
- loops that are not in tail position (see item 4), and calls between Base functions if the force code needs them;
- `bench.py` reads the approximations from the trust report instead of a constant.
