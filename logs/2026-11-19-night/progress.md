# Progress: 2026-11-19 night

Rung 3, `lj_F`: design discussion with the user, started 20:00.

- 177182a `lj_F` defined as `unflatten_pos (-(∇ (flatten_U (lj_U σ ε)) (flatten_pos pos)))`, the same gradient `NewtonForward` uses (user's choice).
- Decision (user): distinct particles become a `plato_restrict` proof argument added over the reals, before differentiation.
- Decision (user): memory is one buffer per array (`ByteArray`), no pointers in memory, stack or heap decided at lowering, typed access through `Storable`. Changes the decision "The bottom of the chain". SPEC proposals rewritten and reviewed by a subagent; its findings folded in (loop invariant for buffer sizes, memory as `Nat → Option ByteArray`, per-access lemmas, `align 1`, owned written buffers, primitive loads only). PLAN rung 3 written.
