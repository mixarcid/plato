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
- [x] Trust report: rules used, counts, places, preconditions, axioms; `bench.py` reads the approximations from it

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
- [x] Loops bound by `let` with code after them; tuple states
- [x] Runtime and entry point: a list of buffers
- [x] Written buffers owned and copied unless exclusive
- [x] Rungs 1 and 2 recompiled on the new model, benchmarks unchanged

**Differentiation over the reals** ([SPEC](SPEC.md#gradients))
- [x] Unflattening as an explicit read, `invFun_flatten`
- [x] `neg_grad_pair_sum`: minus the gradient of a pair sum as a sum over pairs `i < j` of two-entry updates
- [x] `neg_grad_pair_sum` with a chosen coefficient `c`; `unflatten_flatten`
- [x] `grad_symbolic`: derivative and `HasDerivAt` proof of a closed-form `ℝ → ℝ` function
- [x] `pair_force using c`
- [x] Distinct particles as a `plato_restrict` precondition over the reals
- [x] Decidable float form of distinctness, checked by the bench driver with `if h : … then`

**Array results** ([SPEC](SPEC.md#array-results))
- [x] `unflatten3`, `single_unflatten3`
- [x] `plato_view`
- [x] `add_single`, `sub_single`
- [x] `PackedArray.set` with get-after-set lemmas; zero array reads `+0.0`
- [x] Fold of flat states, with loop bounds in scope
- [x] `fn_to_mem` for written arrays and `PackedArray` loop states; `nat_to_u64` stores
- [x] `promote_slots`: atom `i`'s force in the inner loop's state; `fn_to_mem` and `nat_to_u64` for tuple states

**Lowering**
- [x] `lower_store`; loops whose state is a buffer in memory, or a tuple of scalars and the buffer
- [x] The wrapper allocates the output, reads it back from the written buffer as `F64Array (3 * N)`; the runtime call returns written buffers

**Finish**
- [x] Rust baseline `lj_f` with the same operation order; results agree bit for bit
- [x] Benchmark within 10% of Rust
- [x] `docs/TRACE_lj_F.md` from the real stages

## Rung 4a: trajectory

Target: `newton_forward (lj_U σ ε) pos vel (n * dt)` from [lj.lean](../examples/lj.lean), compiled to a time loop of symplectic Euler steps around the rung 3 force code, with `dt` a float input. Within 10% of a Rust baseline and agreeing with it bit for bit. Design in [SPEC](SPEC.md#time-stepping).

**From the ODE to a loop, over the reals**
- [x] `NewtonForward` with `HasDerivAt` and no smoothness; `newton_forward_flat` as `Classical.epsilon`
- [x] Restrictions: float arrays, `dt : F64` with `0 < dt.toReal`, time `n * dt.toReal`
- [x] `HasLim0`, the rule `Limit` on it, `slope_limit`
- [x] `plato_limit`: `Limit` inside the predicate, the scope `{h : ℝ // 0 < h}` holding the proof
- [x] `grid_solution` on the post-Limit predicate, with existence
- [x] `iterate_to_loop`
- [x] `iterate_guard`
- [x] The guard view, removing the fallback (holes `_` in `plato_view`)

**Floats and forces**
- [x] Vector update to an elementwise loop over flat states (`flat_euler`, `update_loop`); force as `lj_F` on points of the flat state
- [x] `Round64` of the update; fold of the time loop state (pairs, `if`, an opaque force `let`); guard in `lj_F`'s `hd` form under a `dite`
- [x] `use_compiled` (`plato_use`): the force replaced by `lj_F.s19` through `lj_F.s19.cert`; the fused update lemma removes the last `ofReal`

**Memory and lowering**
- [x] Guard fused into `lj_F`'s pair loop (`loop_fuse`, `cse_lets`); branch-free flag (`plato_flag`)
- [x] `reuse_buffer` for the force buffer
- [x] `fn_to_mem` for the tuple result; `nat_to_u64`
- [x] LLVM: `i1` constants, `fcmp une`, `and i1`; an `i1` result
- [x] `float_lets`, `bind_loops`: each nested loop in its own `let` before lowering
- [x] Lowering with several written buffers (`x`, `u`, forces) and a tuple result
- [x] Runtime call with read and written buffers; written parameters checked against the stores

**Finish**
- [x] Rust baseline with the same operation order
- [x] Results agree bit for bit; benchmark within 10% of Rust
- [x] `docs/TRACE_newton_forward.md` from the real stages

## Rung 4b: trajectory harness

DCD output through the `World` model, compiled down to POSIX calls. Design in [SPEC](SPEC.md#trajectory-harness). Within 10% of a Rust baseline, and the files agree byte for byte.

**Before approval**
- [ ] `Storable F32`, `Storable UInt32`; `F32.ofF64 = ofReal ∘ toReal`
- [ ] `dcd` in plain Lean with its exact header; Rust baseline; byte comparison through `IO.FS.writeBinFile`
- [ ] `iterate_frames`; the frames loop with the guard flag, through to Base

**Needs your approval (trusted base)**
- [ ] LLVM: `i32`, `fptrunc`, `trunc`, `store float`, `store i32`, `icmp eq`/`slt`, `call`, `unreachable`
- [ ] `World` in `State` and `Result`; `ww` in `exec_loop`
- [ ] Externals `open`, `write`, `close` with checks; `writeBinFile` from them; `stream_writes`
- [ ] `plato_native` for IO stages (`IO Bool`) and its trust-report entry

**Finish**
- [ ] Benchmark within 10% of Rust; files agree byte for byte
- [ ] `docs/TRACE_harness.md` from the real stages
- [ ] PDB output (decimal formatting), a later step
