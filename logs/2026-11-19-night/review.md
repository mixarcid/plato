# Review: 2026-11-19 night

## Done

- **Rung 3 is finished.** `lj_F` compiles from the spec, minus the gradient of `lj_U`, through 20 stages to LLVM. It runs natively, matches the Rust baseline's speed (0.99) and agrees with it bit for bit. The certificate uses only the standard axioms. See [TRACE_lj_F.md](../../docs/TRACE_lj_F.md).
- **Gradient over the reals:** `neg_grad_pair_sum`, `grad_symbolic` and `pair_force … using c`. The directive chooses the force's form, and the derivative is proven.
- **Memory:** one buffer per array, through `Storable`, `PackedArray` and `ByteArray` load/store; a store lowering; buffers in loop states kept in memory; the runtime copies a written buffer unless it is exclusive.
- **`promote_slots`** keeps atom `i`'s force in the inner loop's state. Without it LLVM keeps `out[3i]` in memory (possible aliasing), and the code was 10–15% slower than Rust.
- **Trust report** now lists the preconditions too, and `bench.py` reads the approximations and their counts from it. This closes rung 1's last item.
- **Lowering:** tuple loop states, loops bound by `let` with code after them, and bound proofs without the execution hypotheses (lowering `lj_F` takes 0.3 s, down from 5 s).

## Needs review

1. **Memory model** ([progress](progress.md)), which changed the SPEC decision "The bottom of the chain" with your approval at the start of the run. Points to check in the SPEC proposals:
   - the LLVM memory is `List ByteArray`, so a store on a list of symbolic buffers reduces by `rfl`;
   - the output buffer is the last block, allocated by the wrapper, and read back with `resultBuf`;
   - the function returns `void`;
   - the printer gives every access `align 1`.
2. **`promote_slots` and its lowering** ([progress](progress.md)): a new exact transformation plus an extension of the translator (tuple states, loops in `let` position). Reviewed by a subagent before building.
3. **`Storable.encode_decode`** ([progress](progress.md)): the class now also requires that every byte pattern decodes to a value that encodes back to it. `F64` and `UInt64` satisfy this. A type with invalid byte patterns, such as `Bool`, could not be an instance.
4. **Each pair updates `out[j]` directly** ([progress](progress.md)): the sum is not split into two loops. `loop_fuse`, `sum_single` and the Finset split were removed from the proposal.
5. **Float form of distinctness** ([progress](progress.md)): it is componentwise on `toReal` values, so a caller decides it with `if h : … then`. The restrict's proof argument is a tactic block, because the term form timed out.
6. **Smaller decisions:**
   - the runtime's `callWrite` convention;
   - the `plato_fold … size n` syntax;
   - `pair_force` generalizes the squared distance `t`.

## Benchmarks

| Target | Plato | Rust | Ratio | Results |
|---|---|---|---|---|
| `lj_pair_U` | 2.3 ns | 2.2 ns | 1.01 | bit for bit |
| `lj_U` (n=2000) | 2.63 ms | 2.64 ms | 1.00 | bit for bit |
| `lj_F` (n=2000) | 4.85 ms | 4.76 ms | 1.02 | bit for bit |

`lj_F` is new. Over the last two suite runs it was between 0.99 and 1.02. Rungs 1 and 2 are unchanged on the new memory model.

## Next

Rung 4, the trajectory, starts with a design discussion with you:
- time stepping and its approximation rule (a new rule needs your approval);
- `update_in_place` for positions and velocities;
- calls from the step to `lj_F`;
- IO.

Rungs 1 to 3 have no open items. I stopped here instead of starting rung 4, because its first steps need your decisions.
