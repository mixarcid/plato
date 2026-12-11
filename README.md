# Plato

*NB:* this is rough proof-of-concept that was coded in a pretty vibular manner. I'm currently in the process of rethinking the overall architecture for something that could actually scale up to production HPC workflows.

Plato turns a simple Lean function, or only its specification, into fast native code through a library of small, proven transformations. Loosely inspired by [Rupicola](https://adam.chlipala.net/papers/RupicolaPLDI22/RupicolaPLDI22.pdf).

- The program stays an ordinary Lean term at every stage (a shallow embedding). Each transformation returns a new term and a proof that it equals the old one.
- At the bottom is a tiny subset of Lean (machine scalars, one byte-array memory, special loop functions), which is translated to LLVM with a proof against a Lean semantics of LLVM.
- The only unproven steps are named approximations, such as rounding reals to Float64, recorded in a certificate.
- Plato is not a universal compiler. The library grows only as far as the molecular dynamics example in [examples/lj.lean](examples/lj.lean) needs, first to CPU code as fast as hand-written Rust, then to GPU code.

The design is in [docs/SPEC.md](docs/SPEC.md), the work plan in [docs/PLAN.md](docs/PLAN.md), and the transformations in [docs/TRANSFORMATIONS.md](docs/TRANSFORMATIONS.md).

## Building

Requires [elan](https://github.com/leanprover/elan), Rust, and clang with the LLVM tools (`apt install clang llvm`). Compiled functions are JIT-compiled by clang on first call, so clang is also needed wherever they run; the compiled libraries are cached in `~/.cache/plato`.

```
lake exe cache get      # prebuilt Mathlib
lake build              # library, tests and examples
scripts/bench.sh        # benchmark suite, updates the table below
```

## Benchmarks

Each target runs on the same generated inputs in Plato and in Rust. Times are the minimum over five runs; both functions are timed as non-inlined calls from the same Rust loop, Plato's loaded from its JIT-compiled library. "Results agree" compares Plato's results, computed by calling the compiled function from Lean, with Rust's.

| Target | Compiles | Approximations | Plato | Rust | Ratio | Results agree |
|---|---|---|---|---|---|---|
| `lj_pair_U` | yes | Round64 ×16 | 2.4 ns | 2.3 ns | 1.07 | bit for bit |
| `lj_U` | yes | Round64 ×17 | 2.67 ms | 2.64 ms | 1.01 | bit for bit |
| `lj_F` | yes | Round64 ×27 | 4.77 ms | 4.82 ms | 0.99 | bit for bit |
| trajectory | yes | Limit ×2, Round64 ×32 | 16.63 ms | 16.04 ms | 1.04 | bit for bit |
| fast CPU | no |  |  |  |  |  |
| GPU | no |  |  |  |  |  |
