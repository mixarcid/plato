# Plato: Plan

The first two rungs of [the ladder](SPEC.md#the-ladder) as checklists. Later rungs are planned when rung 2 is finished. Transformation names refer to [TRANSFORMATIONS.md](TRANSFORMATIONS.md).

A box is checked when the item builds, has a test, and is committed.

## Setup

- [ ] Lake project `Plato` with Mathlib pinned, on the toolchain that Mathlib version requires; `lake exe cache get` and `lake build` work from a clean checkout
- [ ] `lj.lean` moved to `examples/` and building
- [ ] Rust crate in `examples/rust/` with one binary per ladder target
- [ ] `scripts/bench.sh`: runs every target, checks Plato's result against Rust's, writes `bench/results/<run>.json`, and rewrites the README table
- [ ] README: overview, build instructions, and the benchmark table listing every ladder target, including those that do not compile

## Rung 1: `lj_pair_U`

Target: `lj_pair_U σ ε p1 p2` compiled to a native function of eight Float64 arguments, with a complete certificate whose only approximation is `Round64`.

This rung has no loops and no memory. Its purpose is to make every layer of the design exist in its thinnest form.

**Float model**
- [ ] `F64`: stored as 64 bits, with `toReal`, `ofReal` (round to nearest), and `add`, `sub`, `mul`, `div` defined as the real operation followed by rounding
- [ ] The lemmas `real_to_float` needs: `(a + b).toReal = rnd (a.toReal + b.toReal)` and the same for the other operations; exact constants
- [ ] `F32` in the same way, with `Round32`

**Certificate**
- [ ] Exact steps in both shapes, `ApproxStep`, and the chain that joins them
- [ ] Rules as relations: `Round64`, `Round32`
- [ ] Approval: a compilation lists its allowed rules; any other rule is an error
- [ ] Trust report: rules used, counts, places, preconditions, axioms

**Compilation session**
- [ ] A way to run a sequence of transformations on a function from tactics, ending with a named compiled definition and its certificate
- [ ] Every stage can be saved as a definition and printed

**Transformations**
- [ ] `inline`, `let_intro`, `rewrite_by`
- [ ] `even_pow_of_norm`, `norm_sq_expand`, `pow_to_mul`
- [ ] `vec_to_scalars`
- [ ] `restrict_to_floats`, `Round64`, `real_to_float`, `const_exact`

**Base and LLVM**
- [ ] Base for straight-line scalar code: what counts as a Base term, and a check that reports the first construct that is not
- [ ] LLVM data type for a function of scalar arguments with `fadd`, `fsub`, `fmul`, `fdiv`, `ret`
- [ ] LLVM semantics for those instructions over `F64`
- [ ] Printer from the data type to LLVM text
- [ ] Translator with `lower_op`, producing the program and the proof

**Native code**
- [ ] The printed LLVM is compiled with clang and LLVM's standard optimizations, without fast-math
- [ ] `lj_pair_U_compiled` is a Lean definition through `LLVM.run`, bound to the native code with `implemented_by`, callable from Lean

**Finish**
- [ ] Rust baseline `lj_pair_u`; results agree bit for bit on a set of test inputs
- [ ] Benchmark row in the README. A single scalar call is dominated by call overhead, so this row reports correctness and the generated instructions; the speed criterion for this code is applied in rung 2, where it runs inside the pair loop
- [ ] `docs/TRACE_lj_pair_U.md` generated from the real stages

## Rung 2: `lj_U`

Target: `lj_U σ ε pos` compiled to the function in [TRACE_lj_U.md](TRACE_lj_U.md), within 10% of the Rust baseline and agreeing with it bit for bit.

**Loops**
- [ ] `Loop.range` over natural numbers and `Loop.rangeU64`, with their basic lemmas (unfolding one iteration, induction over the loop)
- [ ] `sum_to_loop`, `filtered_sum_to_bounds`
- [ ] `accumulator_thread`, `hoist_invariant`
- [ ] `real_to_float` works through loops: the rounding rule applied under a loop binder

**Memory**
- [ ] `Mem`: a byte array with little-endian reads and writes of `F64` and `UInt64`, and the lemmas relating a read to an earlier write
- [ ] `fn_to_mem` for vectors of 3D points and for matrices, with `layout_static`
- [ ] `nat_to_u64` for loop counters and address arithmetic
- [ ] `discharge_bounds`

**Base and LLVM**
- [ ] Base extended with `Loop.rangeU64` and `loadF64`
- [ ] LLVM data type and semantics extended with blocks, `br`, `phi`, `icmp`, integer `add` and `mul`, `getelementptr`, `load`, the memory, and the step budget
- [ ] `lower_loop`, `lower_load_store`

**Lean boundary**
- [ ] `F64Array` backed by a `ByteArray`; `Mem.pack` as the `encode` function, with the proof that the packed buffer holds the data
- [ ] One byte array and scalars cross into native code

**Finish**
- [ ] Rust baseline `lj_u`; results agree bit for bit
- [ ] Benchmark at the largest size that fits the time budget; within 10% of Rust
- [ ] [TRACE_lj_U.md](TRACE_lj_U.md) regenerated from the real stages
