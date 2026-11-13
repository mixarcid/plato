# Review: 2026-11-13 day

## Done

- Project set up: Lake project with Mathlib v4.35.0, Rust baselines, benchmark suite.
- Rung 1 compiles end to end. `lj_pair_U` goes from the spec through 10 stages to an LLVM function, with a kernel-checked certificate: 16 `Round64` uses, axioms `propext`, `Classical.choice`, `Quot.sound` only. See [TRACE_lj_pair_U.md](../../docs/TRACE_lj_pair_U.md).
- Built: the float model, the certificate, the compilation session commands (`plato_start/stage/restrict/approx/fold/lower/native`), the real-number rewrites, the LLVM data type, semantics and printer, and `#plato_report`.
- The native code is the same instructions as Rust's and agrees with it bit for bit.

## Needs review

1. **Native binding and build** ([progress](progress.md)): `lakefile.lean` replaces `lakefile.toml`. Clang runs with `-O3 -ffp-contract=off -fno-slp-vectorize`. The `.ll` is checked in and rewritten at build time. The trusted glue is `@[extern]` over `Float` plus an `implemented_by` wrapper (SPEC "The native boundary"; it fits the existing trusted-base rows).
2. **How rung 1 is timed** ([progress](progress.md)): both functions are non-inlined calls from one Rust loop, with Plato's object linked into the Rust driver. Results are checked through the Lean definition. The rung 1 PLAN line ("speed criterion applied in rung 2") is replaced by this.
3. **Float model trust precondition**, including the IEEE zero-sign rule (SPEC "The float model").
4. **Session design**: views for stages that change type, the let telescope, approximation steps proven by `rfl` (SPEC "The compilation session").
5. **Real stages are let-free**: `inline` is `unfold; zeta`. `let_intro` (CSE, naming `t0`, `t1`, …) is the last real stage.
6. **Pins**: Mathlib v4.35.0; no Lean `module` system (it hides definition bodies).
7. **LLVM side** (SPEC "The LLVM side"): an interpreter over whole blocks with fuel. Straight-line code is proven by `rfl`.

## Benchmarks

| Target | Compiles | Plato | Rust | Ratio | Results |
|---|---|---|---|---|---|
| `lj_pair_U` | yes | 2.3 ns | 2.4 ns | 0.97 | bit for bit |
| `lj_U` | no | | 4.07 ms | | |

The machine is noisy (runs vary by up to 2×); the table takes the minimum of 5 runs.

## Next

- Rung 2, `lj_U`: `Loop.range`/`Loop.rangeU64` with lemmas, `sum_to_loop`, `accumulator_thread`, `hoist_invariant`, rounding under loop binders.
- Memory: `Mem`, `fn_to_mem`, `nat_to_u64`, bounds discharge, and the first precondition, which goes into `Cert` and the trust report.
- LLVM: blocks with `br`/`phi`/`icmp`, `load` and `gep`, induction lemmas for lowering loops, the byte-array boundary.
- `bench.py` reads the approximations from the trust report instead of a constant.
