# Plato: Plan

The first two rungs of [the ladder](SPEC.md#the-ladder) as checklists. Later rungs are planned when rung 2 is finished. Transformation names refer to [TRANSFORMATIONS.md](TRANSFORMATIONS.md).

A box is checked when the item builds, has a test, and is committed.

## Setup

- [x] Lake project `Plato` with Mathlib pinned, on the toolchain that Mathlib version requires; `lake exe cache get` and `lake build` work from a clean checkout
- [x] `lj.lean` moved to `examples/` and building
- [x] Rust crate in `examples/rust/` with one binary per ladder target
- [x] `scripts/bench.sh`: runs every target, checks Plato's result against Rust's, writes `bench/results/<run>.json`, and rewrites the README table
- [x] README: overview, build instructions, and the benchmark table listing every ladder target, including those that do not compile

## Rung 1: `lj_pair_U`

Target: `lj_pair_U σ ε p1 p2` compiled to a native function of eight Float64 arguments, with a complete certificate whose only approximation is `Round64`.

This rung has no loops and no memory. Its purpose is to make every layer of the design exist in its thinnest form.

**Float model**
- [x] `F64`: stored as 64 bits, with `toReal`, `ofReal` (round to nearest), and `add`, `sub`, `mul`, `div` defined as the real operation followed by rounding
- [x] The lemmas `real_to_float` needs: `(a + b).toReal = rnd (a.toReal + b.toReal)` and the same for the other operations; exact constants
- [x] `F32` in the same way, with `Round32`

**Certificate**
- [x] Exact steps in both shapes, `ApproxStep`, and the chain that joins them
- [x] Rules as relations: `Round64`, `Round32`
- [x] Approval: a compilation lists its allowed rules; any other rule is an error
- [ ] Trust report: rules used, counts, places, preconditions, axioms

**Compilation session**
- [x] A way to run a sequence of transformations on a function from tactics, ending with a named compiled definition and its certificate
- [x] Every stage can be saved as a definition and printed

**Transformations**
- [x] `inline`, `let_intro`, `rewrite_by`
- [x] `even_pow_of_norm`, `norm_sq_expand`, `pow_to_mul`
- [x] `vec_to_scalars`
- [x] `restrict_to_floats`, `Round64`, `real_to_float`, `const_exact`

**Base and LLVM**
- [x] Base for straight-line scalar code: what counts as a Base term, and a check that reports the first construct that is not
- [x] LLVM data type for a function of scalar arguments with `fadd`, `fsub`, `fmul`, `fdiv`, `ret`
- [x] LLVM semantics for those instructions over `F64`
- [x] Printer from the data type to LLVM text
- [x] Translator with `lower_op`, producing the program and the proof

**Native code**
- [x] The printed LLVM is JIT-compiled with clang and LLVM's standard optimizations, without fast-math, through the precompiled runtime `PlatoRuntime`
- [x] `lj_pair_U_compiled` (`plato_native`) equals the stage `lj_pair_U.s9` by `rfl`, runs the native code through `implemented_by`, and is callable with `#eval` in the editor and in executables

**Finish**
- [x] Rust baseline `lj_pair_u`; results agree bit for bit on a set of test inputs
- [x] Benchmark row in the README. Both functions are timed as non-inlined calls from the same Rust loop
- [x] `docs/TRACE_lj_pair_U.md` generated from the real stages

## Rung 2: `lj_U`

Target: `lj_U σ ε pos` compiled to the function in [TRACE_lj_U.md](TRACE_lj_U.md), within 10% of the Rust baseline and agreeing with it bit for bit.

**Loops**
- [x] `Loop.range` over natural numbers and `Loop.rangeU64`, with their basic lemmas (unfolding one iteration, induction over the loop)
- [x] `sum_to_loop`, `filtered_sum_to_bounds`
- [x] `accumulator_thread`, `hoist_invariant`
- [x] `real_to_float` works through loops: the rounding rule applied under a loop binder

**Memory**
- [x] Buffers: byte arrays with total little-endian reads of `F64` and `UInt64` through `Storable`
- [x] `fn_to_mem` for vectors of 3D points and for matrices, each array read from its own buffer
- [x] `nat_to_u64` for loop counters and address arithmetic
- [x] `discharge_bounds`

**Base and LLVM**
- [x] Base extended with `Loop.rangeU64` and `ByteArray.load`
- [x] LLVM data type and semantics extended with blocks, `br`, `phi`, `icmp`, integer `add` and `mul`, `getelementptr`, `load`, the memory, and the step budget
- [x] `lower_loop`, `lower_load` (stores come with rung 3)

**Lean boundary**
- [x] `F64Array` backed by a `ByteArray`
- [x] Buffers and scalars cross into native code

**Finish**
- [x] Rust baseline `lj_u`; results agree bit for bit
- [x] Benchmark at the largest size that fits the time budget; within 10% of Rust
- [x] [TRACE_lj_U.md](TRACE_lj_U.md) regenerated from the real stages

## Rung 3: forces, `lj_F`

Target: `lj_F σ ε pos` from [lj.lean](../examples/lj.lean), minus the gradient of `lj_U`, compiled to a loop over pairs `i < j` that adds each pair's force to atom `i` (in registers) and subtracts it from atom `j` (in the output buffer). Within 10% of the Rust baseline and agreeing with it bit for bit.

**Memory model: one buffer per array** ([SPEC](SPEC.md#memory-model-and-data-layout))
- [x] `Storable` with `F64` and `UInt64` instances; byte reads and writes on `ByteArray`; `read_write_same`, `read_write_disjoint`, `size_store`, `write_of_not_fit`
- [x] `PackedArray α n`, `F64Array n := PackedArray F64 n`, `PackedArray.zero n`
- [x] `fn_to_mem` reads each input from its own buffer; `Mem.pack` removed
- [x] LLVM: memory `List ByteArray` in the state, pointers `(block, offset)`, `load` and `store` of `double`, `ret void`, `run` returning the final memory; `align 1` and `noalias` in the printer
- [x] `exec_loop` with the memory a function of the loop state, and a state invariant
- [ ] Loops bound by `let` with code after them; tuple states
- [x] Runtime and entry point: a list of buffers
- [ ] Written buffers owned and copied unless exclusive
- [ ] Rungs 1 and 2 recompiled on the new model, benchmarks unchanged

**Differentiation over the reals** ([SPEC](SPEC.md#gradients))
- [x] Unflattening as an explicit read, `invFun_flatten`
- [x] `neg_grad_pair_sum`: minus the gradient of a pair sum as a sum over pairs `i < j` of two-entry updates
- [ ] `neg_grad_pair_sum` with a chosen coefficient `c`; `unflatten_flatten`
- [ ] `grad_symbolic`: derivative and `HasDerivAt` proof of a closed-form `ℝ → ℝ` function
- [ ] `pair_force using c`
- [ ] Distinct particles as a `plato_restrict` precondition over the reals; decidable float form

**Array results** ([SPEC](SPEC.md#array-results))
- [ ] `single_unflatten3`, `sum_single`; the sum split at the `Finset` level
- [ ] `plato_view`
- [ ] Subtracting `accumulator_thread`, `loop_fuse`, `add_single`
- [ ] `PackedArray.set` with get-after-set lemmas; zero array reads `+0.0`
- [ ] Fold of tuple and flat states, with loop bounds in scope
- [ ] `fn_to_mem` for written arrays and `PackedArray` loop states

**Lowering**
- [ ] `lower_store`; loops with code after them; tuple loop states
- [ ] The wrapper allocates the output, reads it back from the written buffer as `F64Array (3 * N)`

**Finish**
- [x] Rust baseline `lj_pair_u`; results agree bit for bit on a set of test inputs
- [x] Benchmark row in the README. Both functions are timed as non-inlined calls from the same Rust loop
- [x] `docs/TRACE_lj_pair_U.md` generated from the real stages

## Rung 2: `lj_U`

Target: `lj_U σ ε pos` compiled to the function in [TRACE_lj_U.md](TRACE_lj_U.md), within 10% of the Rust baseline and agreeing with it bit for bit.

**Loops**
- [x] `Loop.range` over natural numbers and `Loop.rangeU64`, with their basic lemmas (unfolding one iteration, induction over the loop)
- [x] `sum_to_loop`, `filtered_sum_to_bounds`
- [x] `accumulator_thread`, `hoist_invariant`
- [x] `real_to_float` works through loops: the rounding rule applied under a loop binder

**Memory**
- [x] Buffers: byte arrays with total little-endian reads of `F64` and `UInt64` through `Storable`
- [x] `fn_to_mem` for vectors of 3D points and for matrices, each array read from its own buffer
- [x] `nat_to_u64` for loop counters and address arithmetic
- [x] `discharge_bounds`

**Base and LLVM**
- [x] Base extended with `Loop.rangeU64` and `ByteArray.load`
- [x] LLVM data type and semantics extended with blocks, `br`, `phi`, `icmp`, integer `add` and `mul`, `getelementptr`, `load`, the memory, and the step budget
- [x] `lower_loop`, `lower_load` (stores come with rung 3)

**Lean boundary**
- [x] `F64Array` backed by a `ByteArray`
- [x] Buffers and scalars cross into native code

**Finish**
- [x] Rust baseline `lj_u`; results agree bit for bit
- [x] Benchmark at the largest size that fits the time budget; within 10% of Rust
- [x] [TRACE_lj_U.md](TRACE_lj_U.md) regenerated from the real stages

## Rung 3: forces, `lj_F`

Target: `lj_F σ ε pos` from [lj.lean](../examples/lj.lean), minus the gradient of `lj_U`, compiled to a loop over pairs `i < j` that adds each pair's force to atom `i` (in registers) and subtracts it from atom `j` (in the output buffer). Within 10% of the Rust baseline and agreeing with it bit for bit.

**Memory model: one buffer per array** ([SPEC](SPEC.md#memory-model-and-data-layout))
- [x] `Storable` with `F64` and `UInt64` instances; byte reads and writes on `ByteArray`; `read_write_same`, `read_write_disjoint`, `size_store`, `write_of_not_fit`
- [x] `PackedArray α n`, `F64Array n := PackedArray F64 n`, `PackedArray.zero n`
- [x] `fn_to_mem` reads each input from its own buffer; `Mem.pack` removed
- [x] LLVM: memory `List ByteArray` in the state, pointers `(block, offset)`, `load` and `store` of `double`, `ret void`, `run` returning the final memory; `align 1` and `noalias` in the printer
- [x] `exec_loop` with the memory a function of the loop state, and a state invariant
- [ ] Loops bound by `let` with code after them; tuple states
- [x] Runtime and entry point: a list of buffers
- [ ] Written buffers owned and copied unless exclusive
- [ ] Rungs 1 and 2 recompiled on the new model, benchmarks unchanged

**Differentiation over the reals**
- [x] Unflattening as an explicit read, `invFun_flatten`
- [ ] Distinct particles as a `plato_restrict` precondition over the reals
- [x] `neg_grad_pair_sum`: minus the gradient of a pair sum as a sum over pairs `i < j` of two-entry updates
- [ ] `pair_force`: matches `lj_U`'s pair sum against `neg_grad_pair_sum`, with `φ'` from `grad_symbolic`

**To memory and loops**
- [ ] An output defined as a sum of updates becomes a loop of loads, adds and stores into an output buffer
- [ ] Atom `i`'s force accumulated in registers in the inner loop and stored after it (the stores to atom `j > i` do not touch it)
- [ ] The float accumulation order fixed before `round64`

**Lowering**
- [ ] `lower_store`; loops with code after them; tuple loop states
- [ ] The wrapper allocates the output, reads it back from the written buffer as `F64Array (3 * N)`

**Finish**
- [ ] Rust baseline `lj_f` with the same operation order; results agree bit for bit
- [ ] Benchmark within 10% of Rust
- [ ] `docs/TRACE_lj_F.md` from the real stages
