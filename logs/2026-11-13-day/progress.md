# Progress: 2026-11-13 day

First run. No previous `review.md`.

- Environment: Lean v4.35.0 via elan, Rust 1.99; no system clang/LLVM. Asked the user to `sudo apt install clang llvm`.
- Decision: pin Mathlib `v4.35.0`, matching the installed toolchain (resolves the "Mathlib" open question; needs review).
- Lake project, `lj.lean` moved to `examples/` (6e48460, f16a091). Decision: no Lean `module` system yet, since it hides definition bodies that transformations unfold.
- Rust baselines `lj_pair_u`, `lj_u` with drivers reading a shared f64 input file (825c788). README rewritten with build steps and benchmark table (6d7c8ae).
- Float model `Flt e m` (5c89144). Design reviewed by a subagent; adopted its fixes: IEEE zero-sign rule in the ops (needed for bit-for-bit trust), argmin rounding with a lexicographic tie key, computable `decode` so constants are proven by `decide`, `neg` as sign flip. Trust precondition sharpened: finite inputs, no division by zero, finite results (SPEC float model, needs review).
- Certificate: `Cert` chain, `ApproxStep` with the rule lifted pointwise over the variables in scope, `Round64`/`Round32`, approval via `UsesOnly`, rule report (90be583). User installed clang/LLVM 20.1.8.
- Real rewrites `even_pow_of_norm` (stated over a norm so it doesn't loop), `norm_sq_expand`, `pow_to_mul` simproc, `let_intro` CSE conv tactic; `lj_pair_U` reaches trace stage 4 (eac535c). Decision: real stages work let-free; `let_intro` is the last real stage, later stages keep lets.
- Compilation session (`plato_start`, `plato_stage`, `plato_restrict`), design reviewed by a subagent; adopted views for type-changing stages and the let telescope. `lj_pair_U` compiled through restriction to floats in `examples/lj_pair_U.lean` (8410502). Decision: `inline` is `unfold f; zeta`, since the real stages are let-free.
- `plato_approx … by round64` (one rfl-checked `ApproxStep` per place) and `plato_fold` with `const_exact`: `lj_pair_U.s8` is pure Float64 code matching the Rust baseline op for op; certificate has 16 `Round64` uses and only standard axioms (74b48a8).
- `#plato_report`: rules with counts and places, axioms of the certificate (2e0db7d). Preconditions section waits for the first precondition (rung 2).
- Benchmark suite `scripts/bench.sh` + `scripts/bench.py`: generated inputs, Rust and Plato drivers, results JSON, README table (6982724).
- LLVM layer, reviewed by a subagent (it measured `rfl` at about 0.5 s for 300 instructions and tested the `Float` extern): data type, interpreter (one block per step, structural fuel), printer; `plato_lower` with `NAME.eq` checked by the kernel by `rfl`; `#plato_emit`; `plato_native` (`@[extern]` over `Float` + `implemented_by` wrapper through bits). **Rung 1 compiles**: bit for bit with Rust, ratio 0.97 (3e79f80).
- Decision: `lakefile.toml` → `lakefile.lean`, needed for the `extern_lib` that runs the system clang on `examples/llvm/*.ll`. The `.ll` is checked in and rewritten by `#plato_emit` when the stage changes (3e79f80).
- Decision: clang flags `-O3 -ffp-contract=off -fno-slp-vectorize`. SLP vectorization added shuffles that the Rust baseline's LLVM avoids (2.45 vs 2.3 ns); turning it off gives identical instructions. Semantics unaffected (3e79f80).
- Decision: timing is done by the Rust driver for both implementations (Plato's object file linked through `build.rs`), each a non-inlined call through the same loop. A Lean loop adds about 3 ns of Nat and refcount overhead per call, more than the function itself. The Lean driver checks the results through the compiled definition `lj_pair_U.s9` (3e79f80).
