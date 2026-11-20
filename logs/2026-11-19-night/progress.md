# Progress: 2026-11-19 night

Rung 3, `lj_F`: design discussion with the user, started 20:00.

- 177182a `lj_F` defined as `unflatten_pos (-(∇ (flatten_U (lj_U σ ε)) (flatten_pos pos)))`, the same gradient `NewtonForward` uses (user's choice).
- Decision (user): distinct particles become a `plato_restrict` proof argument added over the reals, before differentiation.
- Decision (user): memory is one buffer per array (`ByteArray`), no pointers in memory, stack or heap decided at lowering, typed access through `Storable`. Changes the decision "The bottom of the chain". SPEC proposals rewritten and reviewed by a subagent; its findings folded in (loop invariant for buffer sizes, memory as `Nat → Option ByteArray`, per-access lemmas, `align 1`, owned written buffers, primitive loads only). PLAN rung 3 written.
- 2c2f7df One buffer per array: `Storable` (F64, UInt64, little-endian, proven round trip), `PackedArray`, LLVM memory `Nat → Option ByteArray` with pointers `(block, offset)`, entry point taking a buffer array, `noalias` and `align 1`. `fn_to_mem` is now a definitional rewrite, `Mem.pack` deleted. lj_U unchanged: 2.61 ms vs 2.65 ms, bit for bit.
- 4e37179 `neg_grad_pair_sum` (new `Plato/Gradient.lean`): minus the gradient of a pair sum over flattened points equals a sum over pairs of two-entry updates; general in N and the dimension, stated with the user's flatten unfolded so the library does not import the examples.
- Force pipeline proposals ("Gradients", "Array results" in SPEC) reviewed by a subagent. Adopted: a decidable float form of the distinctness precondition, the coefficient as an argument of `neg_grad_pair_sum` (no rewriting under `∑ j with i < j`), splitting the sum at the `Finset` level plus `loop_fuse` instead of a special splitting lemma, fold of tuple and flat states with loop bounds in scope, `fn_to_mem` for `PackedArray` loop states.
- 996e58f LLVM memory in the state as `List ByteArray` (a store on a list literal reduces by `rfl`; SPEC proposal changed from a function), `storeF64`, `ret void`, `run` returns result and final memory; `exec_loop` takes the memory as a function of the loop state and an invariant. lj_U unchanged.
- `grad_symbolic` (9ccf6c8) and `pair_force hd using c` (cb7e575): `lj_F` reaches the closed-form pair force at s5 over the reals; certificate uses only the standard axioms.
- Decision (dabe1c1): each pair updates `out[i]` and `out[j]` directly in the inner loop; `loop_fuse`, `sum_single` and the Finset split dropped from the Array results proposal (Needs review).
