# Proposed transformation set for molecular dynamics on CPU

The transformations needed to compile the code in [lj.lean](../examples/lj.lean) to CPU code as fast as hand-written Rust, covering rungs 1 to 5 of [the ladder](SPEC.md#the-ladder). GPU and multithreading are not covered.

An entry's name is a link to its Lean declaration when it is proven; entries without a link are planned.

A worked example using the rung 1 and 2 transformations is in [TRACE_lj_U.md](TRACE_lj_U.md).

## How to read the tables

**Status** is one of:

- **exact**: a proven equality, with no conditions.
- **exact, given …**: a proven equality that needs a precondition or side condition, which is named.
- **approximation**: an [approximation rule](SPEC.md#how-an-approximation-is-recorded). These are the only unproven steps.

**Kind** is one of the [three kinds of transformation](SPEC.md#how-a-transformation-is-represented): a *lemma*, a lemma set with a *driver*, or the *translator*.

**Rung** is the first rung that needs it.

The approximations, in one place:

| Rule | Idealization | Rung |
|---|---|---|
| `Round64` | rounding a real to Float64 leaves it unchanged | 1 |
| `Round32` | the same for Float32 | 1 |
| `Limit dt` | the limit of `E h` as `h → 0` may be replaced by `E dt` | 4 |
| `Negligible δ` | a term proven to be at most `δ` in absolute value may be replaced by 0 | 5 |

Everything else in this document is proven.

## Structure of definitions

| Name | What it does | Status | Kind | Rung |
|---|---|---|---|---|
| [`inline`](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Targeted-Rewriting-with--conv-/) | replaces a call by the body of the called definition; the conv tactic `unfold` | exact | lemma | 1 |
| [`let_intro`](../Plato/Structure.lean) | names the largest repeated subexpression so it is computed once, repeatedly; the proof is `rfl` | exact | driver | 1 |
| [`hoist_invariant`](../Plato/Loop.lean) | moves the `let`s and the largest real or float subterms of a loop body that do not depend on the loop's variables out of the loop, as `let`s; the proof is `rfl` | exact | driver | 2 |
| [`rewrite_by`](../Plato/Structure.lean) | replaces an expression by a given equal one, with the equality proven by a supplied tactic (`ring`, `field_simp`, …). The general escape hatch; Mathlib's conv tactic `equals`. | exact | lemma | 1 |
| [`use_compiled`](../Plato/Use.lean) | a call that is an instance of the start of another function's chain becomes that chain's final stage, read through its view and bound by a `let` before the nearest enclosing `let`; proof arguments are found among the hypotheses in scope or proven by a tactic (`plato_use … by tac`). The callee's certificate is placed in the caller's context with `Cert.map`, so its approximation uses join the caller's; `plato_use` | as the callee's chain | driver | 4a |
| [`inline_let`](../Plato/Use.lean) | substitutes the value of the `let` named `x` into its body; the proof is `rfl` | exact | driver | 4a |

## Real-number algebra

All of these act on real-number expressions and must run before the float conversion, because they are not valid on floats.

| Name | What it does | Status | Kind | Rung |
|---|---|---|---|---|
| [`even_pow_of_norm`](../Plato/Algebra.lean) | `(a / ‖v‖)^(2k)` becomes `(a^2 / ‖v‖^2)^k`, removing the square root | exact | lemma | 1 |
| [`norm_sq_expand`](../Plato/Algebra.lean) | `‖v‖^2` for a vector in ℝ^3 becomes the sum of squared components; `‖a - b‖^2` becomes `dx*dx + dy*dy + dz*dz` | exact | lemma | 1 |
| [`pow_to_mul`](../Plato/Algebra.lean) | a small constant power becomes multiplications: `x^2`, `x^3` directly, `x^(2k)` as `(x^k)^2`; `let_intro` then shares the repeated factors | exact | driver | 1 |
| `div_to_mul_inv` | computes a reciprocal once and multiplies by it, where one value is divided into several times | exact | lemma | 3 |
| `factor_common` | pulls a shared factor out of a group of expressions, for example the scalar part of the three force components | exact | lemma | 3 |

## Calculus

| Name | What it does | Status | Kind | Rung |
|---|---|---|---|---|
| [`grad_symbolic`](../Plato/Deriv.lean) | closes `HasDerivAt F D x` for a closed-form `F : ℝ → ℝ` (constants, the variable, `+`, `-`, negation, `*`, `/`, `^ n`): builds a derivative `D'` with one lemma per construct and leaves `D' = D` and `d ≠ 0` for each nonconstant denominator | proven, exact | driver | 3 |
| [`neg_grad_pair_sum`](../Plato/Gradient.lean) | minus the gradient of `∑ i, ∑ j with i < j, φ i j (‖p i - p j‖²)` over flattened points becomes `∑ i, ∑ j with i < j` of `Pi.single i f - Pi.single j f` with `f = c i j • (p i - p j)`: each pair's force computed once, added to `i` and subtracted from `j`. Unflattening is resolved inside the lemma (`invFun_flatten`); `unflatten_flatten` removes the outer one | proven, exact, given `HasDerivAt (φ i j) (-c i j / 2)` at each pair's squared distance | lemma | 3 |
| [`pair_force hd using c`](../Plato/PairForce.lean) | applies `neg_grad_pair_sum` to the first `-(∇ F x)`: finds `φ` by abstracting `‖P i - P j‖ ^ 2` in the summand, proves each `HasDerivAt` with `grad_symbolic`, `field_simp` and `ring`, with `t ≠ 0` from the distinctness hypothesis `hd` | proven, exact | conv tactic | 3 |

The differentiability condition is an [open question](SPEC.md#open-questions): Lennard-Jones is not differentiable where two particles coincide.

## Limits and time stepping

| Name | What it does | Status | Kind | Rung |
|---|---|---|---|---|
| [`slope_limit`](../Plato/TimeStep.lean) | inside a predicate, `HasDerivAt f L t` becomes `HasLim0 (fun h => h⁻¹ • (f (t + h) - f t)) L` (`hasDerivAt_iff_tendsto_slope_zero`) | exact | lemma | 4a |
| [`Limit dt`](../Plato/Limit.lean) | `HasLim0 E L` becomes `E dt = L` (forward) or `E (-dt) = L` (backward), for `0 < dt` in scope, lifted pointwise over the variables in scope; the rule relates the operators, so it says exactly this | approximation | rule | 4a |
| [`grid_solution`](../Plato/TimeStep.lean) | `Classical.epsilon` of the predicate `Limit dt` leaves, `GridEqs` (start at `(p, v)`, forward velocity and backward position equations for `t ≥ 0`), read at `n * dt`, is `(eulerStep G dt)^[n] (p, v)` with the step `G` named in the directive; a solution exists, built cell by cell | exact, given `0 < dt` | lemma | 4a |
| [`iterate_to_loop`](../Plato/TimeStep.lean) | `step^[n] s` becomes `Loop.range 0 n s (fun _ => step)` | exact | lemma | 4a |
| [`flat_euler`](../Plato/TimeStep.lean) | the guarded symplectic Euler loop on vectors `vecOf m x` becomes, through `vecOf`, a loop on flat states whose step computes the force once and updates the components in a loop (`update_loop`) | exact | lemma | 4a |
| [`fused_update`](../Plato/Float.lean) | `u + d * ofReal (a.toReal - u.toReal)` becomes `u + d * (a - u)`, as patterns; used after an opaque real force becomes a float | exact, given an exponent field | lemma | 4a |
| [`iterate_guard`](../Plato/TimeStep.lean) | `f^[n] s` becomes a loop over `(ok, s)` that applies `f` while a decidable `P s` holds and clears `ok` otherwise, returning the state if `ok` and `f^[n] s` if not; `plato_view` then removes the fallback | exact | lemma | 4a |
| [`guard_flag`](../Plato/Flag.lean) | a loop over `(ok, s)` that steps only while a test passes, `if P s then (ok, f s) else (false, s)`, becomes one that always steps and `and`s the test into the flag, `(ok && P s, f s)`. Both end with the same flag, and with the same state when it is true (`Loop.range_guard_flag`); the view must ignore the state when the flag is false, which `simp` checks. Steps after a failed test compute values that are never read; `plato_flag` | exact under the view | command | 4a |
| [`sqdist_guard`](../Plato/Points.lean) | the distinctness test reads the rounded squared distance in `lj_F`'s order, `sqDistRnd ≠ 0`; on float points it is the float computation (`sqDistRnd_pt3`), and it implies the points differ (`ne_of_sqdist_ne_zero`) | exact | lemma | 4a |

Which integrator results depends only on which difference each derivative uses. Forward for the velocity and backward for the position gives symplectic Euler.

## Sums and loops

| Name | What it does | Status | Kind | Rung |
|---|---|---|---|---|
| [`sum_to_loop`](../Plato/Loop.lean) | a finite sum over `Fin N` becomes a loop from 0 to `N` with an accumulator | exact | lemma | 2 |
| [`filtered_sum_to_bounds`](../Plato/Loop.lean) | a sum over `j` with `i < j` becomes a loop from `i + 1` to `N`, with no test in the body | exact | lemma | 2 |
| [`accumulator_thread`](../Plato/Loop.lean) | an inner loop that sums from 0 and is then added to an outer accumulator instead starts from the outer accumulator | exact (over ℝ) | lemma | 2 |
| [`forall_pairs_loop`](../Plato/Loop.lean) | a test `∀ i j : Fin N, i < j → t = true` becomes a nested loop that `and`s `t` into a flag, the inner loop from `i + 1`; the simproc `forallPairsToLoop` | exact | lemma | 4a |
| [`loop_fuse`](../Plato/Fuse.lean) | two loops `range lo hi a f` and `range lo hi b g` with the same bounds, in the smallest subterm that contains both (looking through its leading `let`s) and using no variable bound inside it, become `let w := range lo hi (a, b) (fun i p => (f i p.1, g i p.2))` with `w.1` and `w.2` in their places, by `Loop.range_pair`; the conv tactic `loop_fuse` | exact | driver | 4a |
| [`float_lets`](../Plato/Fuse.lean) | a `let` moves out of a pair's component, a projection, or another `let`'s value; the proof is `rfl` | exact | driver | 4a |
| [`bind_loops`](../Plato/Fuse.lean) | a loop inside a `let` value or a final value, other than the whole of it, gets a `let` just before, innermost first; the proof is `rfl` | exact | driver | 4a |
| [`cse_lets`](../Plato/Fuse.lean) | a subterm whose value, with the `let`s in scope substituted, is a `let`'s value becomes that `let`'s variable, largest first, compared up to reducible unfolding; the proof is `rfl` | exact | driver | 4a |
| [`add_single`, `sub_single`](../Plato/Points.lean) | `acc + Pi.single k x` becomes `Function.update acc k (acc k + x)`, and likewise for `-`; the conv tactic `add_single` first reassociates additions of functions to the left, then binds each intermediate state with a `let` | exact | conv tactic | 3 |
| [`promote_slots`](../Plato/Promote.lean) | in a loop whose state is a `PackedArray`, the slots written at indices that do not depend on the loop (`out[3i+c]` in the inner loop of `lj_F`) move into the state, which becomes the tuple of the slots' values and the array, and are written back after the loop. By `Loop.range_map`; the body equation by `simp` with `get_set_*`, `set_set_same` and oriented `set_set_comm`; side conditions (slots distinct from each other and from the other writes, in bounds) by `omega` from the loop bounds. The float operations do not change | exact | conv tactic | 3 |
| `filter_superset` | a sum over the elements of a set that pass a test becomes a sum over any smaller candidate set that still contains all passing elements | exact, given the containment proof | lemma | 5 |
| `sum_split_accumulators` | one accumulator becomes several that are combined at the end, which lets the sum use vector instructions | exact (over ℝ) | lemma | optional |

`accumulator_thread` and `sum_split_accumulators` change the order of additions. They are exact over the reals and so must run before the float conversion.

## Algorithms for short-range forces

| Name | What it does | Status | Kind | Rung |
|---|---|---|---|---|
| `Negligible δ` | as a cutoff: drops pair terms beyond a distance `rc`, given a proven bound `δ` on the size of a term at that distance | approximation | lemma | 5 |
| `cell_binning` | sorts particles into a grid of cells of side at least `rc`, built with a counting sort | exact | lemma | 5 |
| `cell_candidates` | the particles within `rc` of particle `i` are all in the 27 cells around `i`'s cell; used with `filter_superset` | exact, given all particles lie inside the grid | lemma | 5 |
| `neighbor_list` | reuses a candidate list built with a larger radius for several time steps, rebuilding when any particle has moved more than half the margin | exact | lemma | 5 |

These replace the O(N²) pair loop with work proportional to N. [lj.lean](../examples/lj.lean) has no periodic boundary; if one is added to the spec, a minimum-image lemma joins this group.

## Floats and machine integers

| Name | What it does | Status | Kind | Rung |
|---|---|---|---|---|
| [`restrict_to_floats`](../Plato/Session.lean) | specializes a real-valued function to inputs that are exactly representable, so its arguments become floats read as reals; the command `plato_restrict`, which carries the certificate through `Cert.map` | exact | driver | 1 |
| [`Round64`, `Round32`](../Plato/Round.lean) | wraps one real arithmetic result in rounding; `plato_approx … by round64` applies it at every operation, innermost first, one certificate step per place | approximation | driver | 1 |
| [`real_to_float`](../Plato/Fold.lean) | after rounding, folds each "round of a real operation on float values" into the float operation, which is equal by definition, and turns each `let` and loop state into a float, top-down; `plato_fold`. A flat state `ℕ → ℝ` becomes a `PackedArray` of floats viewed by `toReals` (`plato_fold … size n`): the zero function is the zero array, and an update at `k` is `set`, with `k < n` proven by `omega` from the loop bounds and index `let`s. Pairs fold by component and `if` by branch, keeping flags and conditions; a `let` of another type is kept, and a vector-valued one is opaque: the innermost rounding around it is unfolded to `ofReal` (its definition), so the operations around it still fold | exact | driver | 1 |
| [`const_exact`](../Plato/Fold.lean) | a natural-number literal below 2^53, such as `4` or `0`, becomes a float constant; the side conditions are proven by `decide` | exact | driver | 1 |
| [`une_zero`](../Plato/Float.lean) | `x.toReal ≠ 0` for a float sum becomes `Flt.une x 0 = true`, IEEE's unordered-or-not-equal comparison (LLVM's `fcmp une`); every float operation's result is finite in the model, and a finite pattern reads as 0 exactly when it is a zero | exact, given an exponent field | lemma | 4a |
| [`nat_to_u64`](../Plato/ToU64.lean) | each natural-number input `N` becomes `let n := N.toUInt64`; natural-number `let`s, sums, products and `Loop.range` become their `UInt64` versions, each buffer read `b.read α a` becomes `b.load α A`, and each write `b.write a x` becomes `b.store A x` | exact, given each sum and product is below `2 ^ 64`, proven by `discharge_bounds` from the loop bounds and the precondition | driver | 2 |
| `real_to_int_floor` | `⌊x⌋` for a float-valued `x` becomes a float-to-integer conversion, for cell indices | exact, given `x` in range | lemma | 5 |

## Data in memory

| Name | What it does | Status | Kind | Rung |
|---|---|---|---|---|
| [`vec_to_scalars`](../examples/lj_pair_U.lean) | a small fixed-size vector argument, such as a point in ℝ^3, becomes separate scalar arguments: a restriction whose encoding builds the vector `!₂[x, y, z]`, then `simp` reads off its components | exact | lemma | 1 |
| [`single_unflatten3`](../Plato/Points.lean) | `Pi.single i v` on points becomes `unflatten3` of three `Pi.single` updates of a flat function at `3i`, `3i+1`, `3i+2`; `unflatten3` is additive, so `map_sum` and `map_sub` move it out of sums | exact | lemma | 3 |
| [`plato_view`](../Plato/Session.lean) | `fun xs => V xs e` becomes `fun xs => e`, with `V` joining the stage's view, for example `unflatten3` taken off a function returning points | exact, by `rfl` | command | 3 |
| [`fn_to_mem`](../Plato/ToMem.lean) | each read `x.get k` of a `PackedArray` becomes `x.1.read α (s * k)` and each write `x.set k y` becomes `x.1.write (s * k) y`, with the element size `s` as a literal; each `let` and loop state whose type holds a `PackedArray` (an array, or a tuple with one inside) becomes its memory form, with each array replaced by its buffer, and a `PackedArray` result is read back with `PackedArray.ofBuf`. Reads, writes and `let`s are equal by definition; each loop by `Loop.range_map` with the map to the memory form | exact | driver | 2, 3 |
| `build_to_mem` | an output array defined by a function of the index becomes a loop of writes into a region of the buffer | exact, given the region is disjoint from what is still read | driver | 3 |
| [`reuse_buffer`](../Plato/Reuse.lean) | a loop whose step builds a value from a fresh `PackedArray.zero F64 n` in its first `let` carries the array in its state instead: the step clears it with a loop of `0.0` stores (`clear_eq_zero`, by `PackedArray.ext`) and keeps the array of the `let`'s value for the next step, so the buffer is allocated once and written in place; by `Loop.range_map` with `Prod.fst`; the conv tactic `reuse_buffer` | exact | driver | 4a |
| `aos_to_soa` | stores `x y z x y z …` as three separate arrays | exact | lemma | optional |
| [`discharge_bounds`](../Plato/Bounds.lean) | proves the in-bounds condition of each memory access from loop bounds and the layout: unfolds `let`s, adds `c * a + c ≤ c * b` for each product with a bounded index `a < b`, then `omega` | exact | driver | 2 |

## Lowering to LLVM

The translator from Base to LLVM, `plato_lower`. It runs twice: once to emit the function, once to build the proof. Each block is checked by the kernel running the LLVM semantics on symbolic registers. Each loop header carries, as `phi`s, every value its body or continuation reads, so no block reads a register from before the last header. One lemma per construct covers the rest: [`exec_loop`](../Plato/LLVM/Exec.lean) for loops, `eval_loadF64` for loads and `storeF64_of` for stores, whose bounds come from `discharge_bounds`. The written buffers' initial values are the last memory blocks, after the read-only inputs; an input that is also a written buffer's initial value gets no block of its own. The function returns the result's one scalar, or `void`, and the stage reads each buffer of the result back from its block of the final memory.

| Name | What it does | Status | Kind | Rung |
|---|---|---|---|---|
| [`lower_op`](../Plato/LLVM/Lower.lean) | a float or `UInt64` operation becomes one LLVM instruction computed where its `let` binds it, a repeated term reuses its register, a constant is its bit pattern | exact | translator | 1 |
| `lower_if` | a conditional becomes a branch and a merge point | exact | translator | 2 |
| [`lower_loop`](../Plato/LLVM/Lower.lean) | a `Loop.rangeU64`, in tail position or bound by a `let`, becomes a header, body and exit, and the code after it continues in the exit; the header's `phi`s carry the counter, each scalar component of the state and every value the body or the code after reads. A state component that is the written buffer stays in memory: the memory at the header holds it, and the invariant is that it keeps its size (`rangeU64_inv`, `size_store`) | exact | translator | 2, 3 |
| [`lower_load`](../Plato/LLVM/Lower.lean) | `b.load F64 a` becomes `getelementptr` on `b`'s pointer argument and `load double`; `b` is a memory block of its own, and the address is proven inside it | exact | translator | 2 |
| [`lower_store`](../Plato/LLVM/Lower.lean) | `b.store a x` on a written buffer's current value becomes `getelementptr` and `store double`; the address is proven inside the buffer from its size | exact | translator | 3 |
| [`lower_bool`](../Plato/LLVM/Lower.lean) | `true`, `false`, `a && b` and `Flt.une a b` become `i1` constants, `and i1` and `fcmp une double`; a `Bool` may be a loop state component and the result | exact | translator | 4a |
| `lower_call` | a call to another Base function becomes an LLVM `call` | exact | translator | 3 |
| `lower_extern` | a POSIX-level operation on the `World` becomes a call to the external function | exact | translator | 4 |

## Input and output

The PDB and DCD encoders are ordinary Plato code, compiled with the groups above. What IO adds:

| Name | What it does | Status | Kind | Rung |
|---|---|---|---|---|
| `inline` on the file API | `writeBinFile` becomes `open`, `write`, `close` | exact | lemma | 4 |
| `stream_writes` | writing a concatenation becomes a sequence of writes, so frames go out as they are produced | exact | lemma | 4 |
| `decimal_digits` | the decimal text of a number rounded to a fixed number of places becomes a digit loop, for PDB coordinates | exact | lemma | 4 |
| `float_bits` | the bytes of a float value become a store of that value, for DCD frames | exact | lemma | 4 |

## What each rung needs

| Rung | Target | Groups used |
|---|---|---|
| 1 | `lj_pair_U` | structure of definitions, real-number algebra, floats, `vec_to_scalars`, `lower_op` |
| 2 | `lj_U` | adds sums and loops, data in memory, `nat_to_u64`, and loops and memory in lowering |
| 3 | forces | adds calculus, writing arrays, `promote_slots`, `lower_store` |
| 4a | trajectory | adds limits and time stepping, `use_compiled`, `plato_flag`, `loop_fuse`, `reuse_buffer`, `bind_loops`, `lower_bool` |
| 4b | trajectory harness | adds input and output, `lower_extern` |
| 5 | fast CPU | adds algorithms for short-range forces, `filter_superset`, `real_to_int_floor` |

Rungs 1 and 2 together need about 20 transformations. That is the size of the first library.
