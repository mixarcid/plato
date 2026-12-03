# Review: 2026-12-02 night

## Done
- **Rung 4a is finished.** `newton_forward` compiles from the ODE spec to native code: 23 stages and a complete certificate. It uses `Limit` ×2 and `Round64` ×32, has three preconditions, and needs no extra axioms. At n=500 for 50 steps it agrees with Rust bit for bit and runs at **1.04×** Rust's time.
- Along the way: the guard is fused into `lj_F`'s pair loop, and the step is made branch-free by `plato_flag`. The force buffer is reused across steps. `float_lets` and `bind_loops` prepare the program for lowering.
- LLVM gained `i1` constants, `fcmp une` and `and i1`. The translator handles several written buffers, `Bool`s and tuple results.
- The runtime call takes read buffers and written buffers separately, and `plato_native` checks which buffers are written against the LLVM stores. `lj_*` are unchanged and still bit for bit.
- `docs/TRACE_newton_forward.md` is generated from the real stages.
- Rung 4b is designed (DCD output), reviewed by a subagent, and written into [SPEC: Trajectory harness](../../docs/SPEC.md#trajectory-harness). `Storable UInt32`/`F32` are built.

## Needs review
1. **Approve 4b's trusted-base additions as one package** ([progress](progress.md), the harness review entry). Nothing past `Storable F32` can be built without it. The package:
   - the `World` model and the externals `open`/`write`/`close`, every result checked, aborting through `unreachable`;
   - the NUL-terminated path;
   - the `IO Bool` binding, which is not equal to the stage by `rfl` and so is a new trusted kind;
   - the LLVM instructions `i32`, `fptrunc`, `trunc`, `store float`/`i32`, `icmp eq`/`slt`, `call` and `unreachable`.
   
   Recommended: approve.
2. **4b scope: DCD first, PDB later.** PDB needs proven decimal formatting. Recommended: yes, with a hand-written PDB as the topology for now.
3. **Guard view for the harness.** The harness returns the flag. The file's contents are claimed only when the flag is true, but it is proven that no other file changes. Recommended: as designed.
4. **The runtime boundary** ([progress](progress.md), the lowering review entry). The runtime call takes two arrays: read buffers, borrowed, and written buffers, owned and copied unless exclusive. The written set is derived from the stores in the LLVM function, not trusted from the translator. This is the approved `callWrite` in its final shape; `callWrite` itself is deleted.
5. **The precondition wording** in [SPEC: float model](../../docs/SPEC.md#the-float-model). Steps after the flag turns false may divide by zero; the precondition now covers only values that reach the result.
6. **An intermittent Lean segfault.** `lake build newton_forward` crashed twice (exit 139) on the first build after a change. The next 21 builds passed, cold and warm JIT cache alike. It did not reproduce, and I'm watching for it.

## Benchmarks
| Target | Ratio |
|---|---|
| `lj_pair_U` | 1.07 |
| `lj_U` | 1.01 |
| `lj_F` | 0.99 |
| trajectory | **1.04** (new; 16.6 ms vs 16.0 ms) |

All four agree with Rust bit for bit.

## Next
- **If the 4b package is approved:**
  1. LLVM instructions, then the `World` in `State`/`exec_loop`.
  2. The externals and `stream_writes`.
  3. `iterate_frames`, then the DCD harness compiled end to end.
  4. The Rust baseline with a byte-for-byte comparison.
- **Meanwhile, without approval:**
  - `iterate_frames` and the frames loop through to Base;
  - `dcd` in plain Lean, run through Lean's `Float32` as untrusted test scaffolding.
