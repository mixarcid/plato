# Example compilation: `newton_forward` from spec to LLVM

The trajectory `newton_forward (lj_U σ ε) pos vel t` from [lj.lean](../examples/lj.lean), positions and velocities at time `t` of Newton's equations with a velocity damping term, compiled by the directives in [newton_forward.lean](../examples/newton_forward.lean). Each stage below is the definition `newton_forward.s<k>` that the directive produces, as `#print` shows it; the type is shown where it changes. Transformation names refer to [TRANSFORMATIONS.md](TRANSFORMATIONS.md). The force code comes from `lj_F`'s chain, traced in [TRACE_lj_F.md](TRACE_lj_F.md).

## Summary

| Stage | Directive | Transformation | Status |
|---|---|---|---|
| s0 | `plato_start` | source | |
| s1 | `plato_restrict` | to float arrays, `dt : F64`, time `n * dt` | exact, on float inputs |
| s2 | `plato_stage` | `inline`, `slope_limit` | exact |
| s3 | `plato_limit` | `Limit`, backward and forward | **approximation** |
| s4 | `plato_stage` | `grid_solution` | exact, given `0 < dt` |
| s5 | `plato_view` | `unflatten_pos` taken off the result | exact, by `rfl` |
| s6 | `plato_stage` | `iterate_guard`, `iterate_to_loop` | exact |
| s7 | `plato_view` | the guard view: flag and state, no fallback | exact under the view |
| s8 | `plato_stage` | `flat_euler`, `update_loop` | exact |
| s9 | `plato_view` | `vecOf` taken off the result | exact, by `rfl` |
| s10 | `plato_stage` | force as `lj_F` on points of the flat state | exact |
| s11 | `plato_approx` | `Round64` on the update, 5 places | **approximation** |
| s12 | `plato_fold` | `real_to_float`, fold of flat states | exact |
| s13 | `plato_stage` | the guard in `lj_F`'s `r²` form | exact |
| s14 | `plato_use` | `use_compiled`: the force is `lj_F.s17` | exact, by `lj_F.s17.cert` |
| s15 | `plato_stage` | the fused update lemma removes `ofReal` | exact |
| s16 | `plato_stage` | `lj_F.s17` inlined; the guard as a Boolean pair loop | exact |
| s17 | `plato_flag` | branch-free flag | exact under the view |
| s18 | `plato_stage` | `float_lets`, `loop_fuse`, `cse_lets` | exact |
| s19 | `plato_stage` | `reuse_buffer` | exact |
| s20 | `plato_stage` | `fn_to_mem` | exact |
| s21 | `plato_stage` | `nat_to_u64`, `discharge_bounds` | exact, given the size bounds |
| s22 | `plato_stage` | `float_lets`, `bind_loops` | exact, by `rfl` |
| s23 | `plato_lower` | `lower_op`, `lower_loop`, `lower_load`, `lower_store`, `lower_bool` | exact |
| | `plato_native` | JIT-compiled native code | equal by `rfl` |

The approximations are `Limit`, the difference quotient at `dt` in place of the derivative, and `Round64`: 5 places in the update and `lj_F`'s 27, which join through `plato_use`. Stages s1 to s10 work over the reals. The preconditions are the size bound `16 N² + 24 N < 2^64`, `n < 2^64` and `0 < dt`.

## Rust target

The baseline in [lib.rs](../examples/rust/src/lib.rs), around `lj_f` from rung 3. The LLVM of s23 does the same float operations in the same order, so the positions and velocities agree bit for bit. The Rust baseline does not compute the flag; the extra comparison and `and` per pair are part of Plato's time.

```rust
pub fn trajectory(n: usize, steps: usize, dt: f64, sigma: &[f64], eps: &[f64], pos: &mut [f64],
                  vel: &mut [f64], force: &mut [f64]) {
    for _ in 0..steps {
        lj_f(n, sigma, eps, pos, force);
        for ((x, u), f) in pos[..3 * n].iter_mut().zip(&mut vel[..3 * n]).zip(&force[..3 * n]) {
            *u = *u + dt * (*f - *u);
            *x = *x + dt * *u;
        }
    }
}
```

## s0: source

`newton_forward F pos vel t` is `Classical.epsilon` of the predicate "starts at `(pos, vel)`, `x' = u` and `u' = -∇U x - u` for `t ≥ 0`", read at `t`. It states no smoothness: derivatives are `HasDerivAt`.

```lean
fun N σ ε pos vel t a => newton_forward (lj_U σ ε) pos vel t a
```

## s1: restriction to floats

The inputs become float arrays, `dt` a float with `0 < dt.toReal`, and the time `n * dt`. The size bound and `n < 2^64` are preconditions for the memory and integer stages.

```lean
(N : ℕ) →
  16 * (N * N) + 24 * N < 2 ^ 64 →
    F64Array (N * N) →
      F64Array (N * N) →
        F64Array (3 * N) → F64Array (3 * N) → (n : ℕ) → n < 2 ^ 64 → (dt : F64) → 0 < Flt.toReal dt → Positions N
```

```lean
fun N _h σ ε pos vel n _hn dt _hdt a =>
  newton_forward
    (lj_U (fun i j => Flt.toReal (PackedArray.get σ (N * ↑i + ↑j))) fun i j =>
      Flt.toReal (PackedArray.get ε (N * ↑i + ↑j)))
    (fun i =>
      pt3 (Flt.toReal (PackedArray.get pos (3 * ↑i))) (Flt.toReal (PackedArray.get pos (3 * ↑i + 1)))
        (Flt.toReal (PackedArray.get pos (3 * ↑i + 2))))
    (fun i =>
      pt3 (Flt.toReal (PackedArray.get vel (3 * ↑i))) (Flt.toReal (PackedArray.get vel (3 * ↑i + 1)))
        (Flt.toReal (PackedArray.get vel (3 * ↑i + 2))))
    (↑n * Flt.toReal dt) a
```

## s2: `inline`, `slope_limit`

Unfolds the definitions; each derivative is the limit of a slope, `HasLim0`.

```lean
fun N _h σ ε pos vel n _hn dt _hdt a =>
  unflatten_pos
    ((Classical.epsilon fun s =>
          (s.1 0 =
              flatten_pos fun i =>
                pt3 (Flt.toReal (PackedArray.get pos (3 * ↑i))) (Flt.toReal (PackedArray.get pos (3 * ↑i + 1)))
                  (Flt.toReal (PackedArray.get pos (3 * ↑i + 2)))) ∧
            (s.2 0 =
                flatten_pos fun i =>
                  pt3 (Flt.toReal (PackedArray.get vel (3 * ↑i))) (Flt.toReal (PackedArray.get vel (3 * ↑i + 1)))
                    (Flt.toReal (PackedArray.get vel (3 * ↑i + 2)))) ∧
              ∀ t ≥ 0,
                HasLim0 (fun h => h⁻¹ • (s.1 (t + h) - s.1 t)) (s.2 t) ∧
                  HasLim0 (fun h => h⁻¹ • (s.2 (t + h) - s.2 t))
                    (-gradient
                          (flatten_U
                            (lj_U (fun i j => Flt.toReal (PackedArray.get σ (N * ↑i + ↑j))) fun i j =>
                              Flt.toReal (PackedArray.get ε (N * ↑i + ↑j))))
                          (s.1 t) -
                      s.2 t)).1
      (↑n * Flt.toReal dt))
    a
```

## s3: `Limit`

The rule `Limit` replaces each `HasLim0` by the slope at one step: the position's at `-dt` (backward), the velocity's at `dt` (forward). This is symplectic Euler, one force evaluation per step.

```lean
fun N _h σ ε pos vel n _hn dt _hdt a =>
  unflatten_pos
    ((Classical.epsilon fun s =>
          (s.1 0 =
              flatten_pos fun i =>
                pt3 (Flt.toReal (PackedArray.get pos (3 * ↑i))) (Flt.toReal (PackedArray.get pos (3 * ↑i + 1)))
                  (Flt.toReal (PackedArray.get pos (3 * ↑i + 2)))) ∧
            (s.2 0 =
                flatten_pos fun i =>
                  pt3 (Flt.toReal (PackedArray.get vel (3 * ↑i))) (Flt.toReal (PackedArray.get vel (3 * ↑i + 1)))
                    (Flt.toReal (PackedArray.get vel (3 * ↑i + 2)))) ∧
              ∀ t ≥ 0,
                (-Flt.toReal dt)⁻¹ • (s.1 (t + -Flt.toReal dt) - s.1 t) = s.2 t ∧
                  (Flt.toReal dt)⁻¹ • (s.2 (t + Flt.toReal dt) - s.2 t) =
                    -gradient
                          (flatten_U
                            (lj_U (fun i j => Flt.toReal (PackedArray.get σ (N * ↑i + ↑j))) fun i j =>
                              Flt.toReal (PackedArray.get ε (N * ↑i + ↑j))))
                          (s.1 t) -
                      s.2 t).1
      (↑n * Flt.toReal dt))
    a
```

## s4: `grid_solution`

Every solution of the stepped predicate equals the iterated step at `n * dt`, and one exists, so `Classical.epsilon` is `eulerStep^[n]`.

```lean
fun N _h σ ε pos vel n _hn dt _hdt a =>
  unflatten_pos
    ((eulerStep
            (fun x u =>
              -gradient
                    (flatten_U
                      (lj_U (fun i j => Flt.toReal (PackedArray.get σ (N * ↑i + ↑j))) fun i j =>
                        Flt.toReal (PackedArray.get ε (N * ↑i + ↑j))))
                    x -
                u)
            (Flt.toReal dt))^[n]
        (flatten_pos fun i =>
            pt3 (Flt.toReal (PackedArray.get pos (3 * ↑i))) (Flt.toReal (PackedArray.get pos (3 * ↑i + 1)))
              (Flt.toReal (PackedArray.get pos (3 * ↑i + 2))),
          flatten_pos fun i =>
            pt3 (Flt.toReal (PackedArray.get vel (3 * ↑i))) (Flt.toReal (PackedArray.get vel (3 * ↑i + 1)))
              (Flt.toReal (PackedArray.get vel (3 * ↑i + 2))))).1
    a
```

## s5: view

`unflatten_pos` is taken off the result; the compiled function returns the flat positions.

## s6: `iterate_guard`, `iterate_to_loop`

The forces equal the compiled ones only at distinct positions, so the iteration becomes a loop carrying a flag that applies the step while every pair's squared distance, rounded in `lj_F`'s order, is nonzero. When the flag stays true the result is `eulerStep^[n]`.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  have r :=
    Loop.range 0 n
      (true,
        flatten_pos fun i =>
          pt3 (Flt.toReal (PackedArray.get pos (3 * ↑i))) (Flt.toReal (PackedArray.get pos (3 * ↑i + 1)))
            (Flt.toReal (PackedArray.get pos (3 * ↑i + 2))),
        flatten_pos fun i =>
          pt3 (Flt.toReal (PackedArray.get vel (3 * ↑i))) (Flt.toReal (PackedArray.get vel (3 * ↑i + 1)))
            (Flt.toReal (PackedArray.get vel (3 * ↑i + 2))))
      fun x q =>
      if ∀ (i j : Fin N), i < j → sqDistRnd (unflatten_pos q.2.1 i) (unflatten_pos q.2.1 j) ≠ 0 then
        (q.1,
          eulerStep
            (fun x u =>
              -gradient
                    (flatten_U
                      (lj_U (fun i j => Flt.toReal (PackedArray.get σ (N * ↑i + ↑j))) fun i j =>
                        Flt.toReal (PackedArray.get ε (N * ↑i + ↑j))))
                    x -
                u)
            (Flt.toReal dt) q.2)
      else (false, q.2);
  if r.1 = true then r.2.1
  else
    ((eulerStep
            (fun x u =>
              -gradient
                    (flatten_U
                      (lj_U (fun i j => Flt.toReal (PackedArray.get σ (N * ↑i + ↑j))) fun i j =>
                        Flt.toReal (PackedArray.get ε (N * ↑i + ↑j))))
                    x -
                u)
            (Flt.toReal dt))^[n]
        (flatten_pos fun i =>
            pt3 (Flt.toReal (PackedArray.get pos (3 * ↑i))) (Flt.toReal (PackedArray.get pos (3 * ↑i + 1)))
              (Flt.toReal (PackedArray.get pos (3 * ↑i + 2))),
          flatten_pos fun i =>
            pt3 (Flt.toReal (PackedArray.get vel (3 * ↑i))) (Flt.toReal (PackedArray.get vel (3 * ↑i + 1)))
              (Flt.toReal (PackedArray.get vel (3 * ↑i + 2))))).1
```

## s7: the guard view

The view returns the flag and the state and reads the state only when the flag is true, so the fallback is a hole and disappears.

```lean
(N : ℕ) →
  16 * (N * N) + 24 * N < 2 ^ 64 →
    F64Array (N * N) →
      F64Array (N * N) →
        F64Array (3 * N) →
          F64Array (3 * N) → (n : ℕ) → n < 2 ^ 64 → (dt : F64) → 0 < Flt.toReal dt → Bool × (ℝ^N * 3) × ℝ^N * 3
```

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  Loop.range 0 n
    (true,
      flatten_pos fun i =>
        pt3 (Flt.toReal (PackedArray.get pos (3 * ↑i))) (Flt.toReal (PackedArray.get pos (3 * ↑i + 1)))
          (Flt.toReal (PackedArray.get pos (3 * ↑i + 2))),
      flatten_pos fun i =>
        pt3 (Flt.toReal (PackedArray.get vel (3 * ↑i))) (Flt.toReal (PackedArray.get vel (3 * ↑i + 1)))
          (Flt.toReal (PackedArray.get vel (3 * ↑i + 2))))
    fun x q =>
    if ∀ (i j : Fin N), i < j → sqDistRnd (unflatten_pos q.2.1 i) (unflatten_pos q.2.1 j) ≠ 0 then
      (q.1,
        eulerStep
          (fun x u =>
            -gradient
                  (flatten_U
                    (lj_U (fun i j => Flt.toReal (PackedArray.get σ (N * ↑i + ↑j))) fun i j =>
                      Flt.toReal (PackedArray.get ε (N * ↑i + ↑j))))
                  x -
              u)
          (Flt.toReal dt) q.2)
    else (false, q.2)
```

## s8: `flat_euler`, `update_loop`

The state becomes flat `ℕ → ℝ` functions, and the vector update an elementwise loop with `Function.update`. The force is a `let`.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  Prod.map id (Prod.map (vecOf (N * 3)) (vecOf (N * 3)))
    (Loop.range 0 n (true, fun k => Flt.toReal (PackedArray.get pos k), fun k => Flt.toReal (PackedArray.get vel k))
      fun x q =>
      if
          ∀ (i j : Fin N),
            i < j →
              sqDistRnd (unflatten_pos (vecOf (N * 3) q.2.1, vecOf (N * 3) q.2.2).1 i)
                  (unflatten_pos (vecOf (N * 3) q.2.1, vecOf (N * 3) q.2.2).1 j) ≠
                0 then
        (q.1,
          have f :=
            -gradient
                (flatten_U
                  (lj_U (fun i j => Flt.toReal (PackedArray.get σ (N * ↑i + ↑j))) fun i j =>
                    Flt.toReal (PackedArray.get ε (N * ↑i + ↑j))))
                (vecOf (N * 3) q.2.1);
          Loop.range 0 (N * 3) q.2 fun k s =>
            have v := s.2 k + Flt.toReal dt * (flatOf f k - s.2 k);
            (Function.update s.1 k (s.1 k + Flt.toReal dt * v), Function.update s.2 k v))
      else (false, q.2))
```

## s9: view

`vecOf` is taken off the result.

## s10: the force as `lj_F`

The gradient becomes `lj_F` on the points of the flat state, and the guard reads the state directly.

## s11: `Round64`

The update's five operations are rounded. The force is not: it is rounded inside `lj_F`'s own chain.

```lean
          have v := Flt.rnd 11 52 (s.2 k + Flt.rnd 11 52 (Flt.toReal dt * Flt.rnd 11 52 (flatOf f k - s.2 k)));
          (Function.update s.1 k (Flt.rnd 11 52 (s.1 k + Flt.rnd 11 52 (Flt.toReal dt * v))), Function.update s.2 k v))
```

## s12: `real_to_float`, fold

The states become `F64Array`s and each rounded operation a float operation. The force stays a real vector; `rnd (f k - u k)` folds by the last-resort rule `rnd r = (ofReal r).toReal`.

```lean
(N : ℕ) →
  16 * (N * N) + 24 * N < 2 ^ 64 →
    F64Array (N * N) →
      F64Array (N * N) →
        F64Array (3 * N) →
          F64Array (3 * N) →
            (n : ℕ) → n < 2 ^ 64 → (dt : F64) → 0 < Flt.toReal dt → Bool × F64Array (3 * N) × F64Array (3 * N)
```

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  Loop.range 0 n (true, pos, vel) fun x q =>
    if
        ∀ (i j : Fin N),
          i < j →
            sqDistRnd
                (pt3 (PackedArray.toReals q.2.1 (3 * ↑i)) (PackedArray.toReals q.2.1 (3 * ↑i + 1))
                  (PackedArray.toReals q.2.1 (3 * ↑i + 2)))
                (pt3 (PackedArray.toReals q.2.1 (3 * ↑j)) (PackedArray.toReals q.2.1 (3 * ↑j + 1))
                  (PackedArray.toReals q.2.1 (3 * ↑j + 2))) ≠
              0 then
      (q.1,
        let f :=
          flatten_pos
            (lj_F (fun i j => Flt.toReal (PackedArray.get σ (N * ↑i + ↑j)))
              (fun i j => Flt.toReal (PackedArray.get ε (N * ↑i + ↑j))) fun i =>
              pt3 (PackedArray.toReals q.2.1 (3 * ↑i)) (PackedArray.toReals q.2.1 (3 * ↑i + 1))
                (PackedArray.toReals q.2.1 (3 * ↑i + 2)));
        Loop.range 0 (N * 3) (q.2.1, q.2.2) fun k s =>
          let v := PackedArray.get s.2 k + dt * Flt.ofReal (flatOf f k - (PackedArray.get s.2 k).toReal);
          (PackedArray.set s.1 k (PackedArray.get s.1 k + dt * v), PackedArray.set s.2 k v))
    else (false, q.2.1, q.2.2)
```

## s13: the guard in `r²` form

`sqDistRnd` unfolds to `lj_F`'s float operations, so its result can later be shared with the force's `r²`.

## s14: `use_compiled`

`plato_use` replaces the force by `lj_F.s17`, the stage of `lj_F` after `promote_slots`, through `lj_F.s17.cert`; its `hd` argument (the `⋯`) is proven from the guard. `lj_F`'s approximations join this certificate here.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  Loop.range 0 n (true, pos, vel) fun x q =>
    if x :
        ∀ (i j : Fin N),
          i < j →
            Flt.toReal
                ((PackedArray.get q.2.1 (3 * ↑i) - PackedArray.get q.2.1 (3 * ↑j)) *
                      (PackedArray.get q.2.1 (3 * ↑i) - PackedArray.get q.2.1 (3 * ↑j)) +
                    (PackedArray.get q.2.1 (3 * ↑i + 1) - PackedArray.get q.2.1 (3 * ↑j + 1)) *
                      (PackedArray.get q.2.1 (3 * ↑i + 1) - PackedArray.get q.2.1 (3 * ↑j + 1)) +
                  (PackedArray.get q.2.1 (3 * ↑i + 2) - PackedArray.get q.2.1 (3 * ↑j + 2)) *
                    (PackedArray.get q.2.1 (3 * ↑i + 2) - PackedArray.get q.2.1 (3 * ↑j + 2))) ≠
              0 then
      (q.1,
        let r := lj_F.s17 N _h σ ε q.2.1 ⋯;
        have f := flatten_pos ((unflatten3 N) r.toReals);
        Loop.range 0 (N * 3) (q.2.1, q.2.2) fun k s =>
          have v := PackedArray.get s.2 k + dt * Flt.ofReal (flatOf f k - (PackedArray.get s.2 k).toReal);
          (PackedArray.set s.1 k (PackedArray.get s.1 k + dt * v), PackedArray.set s.2 k v))
    else (false, q.2.1, q.2.2)
```

## s15: the fused update lemma

`u + d * ofReal (a.toReal - u.toReal) = u + d * (a - u)` removes the last `ofReal`. The update is now the Rust baseline's float operations.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  Loop.range 0 n (true, pos, vel) fun x q =>
    if h :
        ∀ (i j : Fin N),
          i < j →
            Flt.toReal
                ((PackedArray.get q.2.1 (3 * ↑i) - PackedArray.get q.2.1 (3 * ↑j)) *
                      (PackedArray.get q.2.1 (3 * ↑i) - PackedArray.get q.2.1 (3 * ↑j)) +
                    (PackedArray.get q.2.1 (3 * ↑i + 1) - PackedArray.get q.2.1 (3 * ↑j + 1)) *
                      (PackedArray.get q.2.1 (3 * ↑i + 1) - PackedArray.get q.2.1 (3 * ↑j + 1)) +
                  (PackedArray.get q.2.1 (3 * ↑i + 2) - PackedArray.get q.2.1 (3 * ↑j + 2)) *
                    (PackedArray.get q.2.1 (3 * ↑i + 2) - PackedArray.get q.2.1 (3 * ↑j + 2))) ≠
              0 then
      (q.1,
        have r := lj_F.s17 N _h σ ε q.2.1 ⋯;
        Loop.range 0 (N * 3) (q.2.1, q.2.2) fun k s =>
          have v := PackedArray.get s.2 k + dt * (r.get k - PackedArray.get s.2 k);
          (PackedArray.set s.1 k (PackedArray.get s.1 k + dt * v), PackedArray.set s.2 k v))
    else (false, q.2.1, q.2.2)
```

## s16: `lj_F.s17` inlined, the guard as a loop

`lj_F.s17` unfolds into the step. `forallPairsToLoop` turns the decidable guard into a nested Boolean loop over the same pairs, and `toReal_add_ne_zero_iff` turns `r².toReal ≠ 0` into `Flt.une r² 0`.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  Loop.range 0 n (true, pos, vel) fun x q =>
    if
        (Loop.range 0 N true fun i b =>
            Loop.range (i + 1) N b fun j b =>
              b &&
                ((PackedArray.get q.2.1 (3 * i) - PackedArray.get q.2.1 (3 * j)) *
                          (PackedArray.get q.2.1 (3 * i) - PackedArray.get q.2.1 (3 * j)) +
                        (PackedArray.get q.2.1 (3 * i + 1) - PackedArray.get q.2.1 (3 * j + 1)) *
                          (PackedArray.get q.2.1 (3 * i + 1) - PackedArray.get q.2.1 (3 * j + 1)) +
                      (PackedArray.get q.2.1 (3 * i + 2) - PackedArray.get q.2.1 (3 * j + 2)) *
                        (PackedArray.get q.2.1 (3 * i + 2) - PackedArray.get q.2.1 (3 * j + 2))).une
                  (Flt.zero false)) =
          true then
      (q.1,
        have r :=
          Loop.range 0 N (PackedArray.zero F64 (3 * N)) fun i acc =>
            have t17 := 3 * i;
            have t14 := t17 + 1;
            have t12 := t17 + 2;
            have c0 := PackedArray.get q.2.1 t17;
            have c1 := PackedArray.get q.2.1 t12;
            have c2 := PackedArray.get q.2.1 t14;
            have p :=
              Loop.range (i + 1) N (acc.get t17, acc.get t14, acc.get t12, acc) fun j p =>
                have t16 := 3 * j;
                have t15 := N * i + j;
                have t13 := t16 + 2;
                have t11 := t16 + 1;
                have t10 := PackedArray.get σ t15;
                have t9 := c0 - PackedArray.get q.2.1 t16;
                have t8 := c1 - PackedArray.get q.2.1 t13;
                have t7 := c2 - PackedArray.get q.2.1 t11;
                have t6 := t9 * t9 + t7 * t7 + t8 * t8;
                have t5 := t10 * t10 / t6;
                have t4 := t5 * t5 * t5;
                have t3 :=
                  F64.ofUInt64 4627448617123184640 * PackedArray.get ε t15 *
                      (F64.ofUInt64 4611686018427387904 * (t4 * t4) - t4) /
                    t6;
                have t2 := t3 * t9;
                have t1 := t3 * t8;
                have t0 := t3 * t7;
                have s3 := p.2.2.2.set t16 (p.2.2.2.get t16 - t2);
                have s4 := s3.set t11 (s3.get t11 - t0);
                have s := s4.set t13 (s4.get t13 - t1);
                (p.1 + t2, p.2.1 + t0, p.2.2.1 + t1, s);
            ((p.2.2.2.set t17 p.1).set t14 p.2.1).set t12 p.2.2.1;
        Loop.range 0 (N * 3) (q.2.1, q.2.2) fun k s =>
          have v := PackedArray.get s.2 k + dt * (r.get k - PackedArray.get s.2 k);
          (PackedArray.set s.1 k (PackedArray.get s.1 k + dt * v), PackedArray.set s.2 k v))
    else (false, q.2.1, q.2.2)
```

## s17: `plato_flag`

`if P s then (ok, f s) else (false, s)` becomes `(ok && P s, f s)`. Exact under the view: when the flag is false the state is not read, so no conditional reaches memory or LLVM.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  Loop.range 0 n (true, pos, vel) fun x q =>
    (q.1 &&
        Loop.range 0 N true fun i b =>
          Loop.range (i + 1) N b fun j b =>
            b &&
              ((PackedArray.get q.2.1 (3 * i) - PackedArray.get q.2.1 (3 * j)) *
                        (PackedArray.get q.2.1 (3 * i) - PackedArray.get q.2.1 (3 * j)) +
                      (PackedArray.get q.2.1 (3 * i + 1) - PackedArray.get q.2.1 (3 * j + 1)) *
                        (PackedArray.get q.2.1 (3 * i + 1) - PackedArray.get q.2.1 (3 * j + 1)) +
                    (PackedArray.get q.2.1 (3 * i + 2) - PackedArray.get q.2.1 (3 * j + 2)) *
                      (PackedArray.get q.2.1 (3 * i + 2) - PackedArray.get q.2.1 (3 * j + 2))).une
                (Flt.zero false),
      have r :=
        Loop.range 0 N (PackedArray.zero F64 (3 * N)) fun i acc =>
          have t17 := 3 * i;
          have t14 := t17 + 1;
          have t12 := t17 + 2;
          have c0 := PackedArray.get q.2.1 t17;
          have c1 := PackedArray.get q.2.1 t12;
          have c2 := PackedArray.get q.2.1 t14;
          have p :=
            Loop.range (i + 1) N (acc.get t17, acc.get t14, acc.get t12, acc) fun j p =>
              have t16 := 3 * j;
              have t15 := N * i + j;
              have t13 := t16 + 2;
              have t11 := t16 + 1;
              have t10 := PackedArray.get σ t15;
              have t9 := c0 - PackedArray.get q.2.1 t16;
              have t8 := c1 - PackedArray.get q.2.1 t13;
              have t7 := c2 - PackedArray.get q.2.1 t11;
              have t6 := t9 * t9 + t7 * t7 + t8 * t8;
              have t5 := t10 * t10 / t6;
              have t4 := t5 * t5 * t5;
              have t3 :=
                F64.ofUInt64 4627448617123184640 * PackedArray.get ε t15 *
                    (F64.ofUInt64 4611686018427387904 * (t4 * t4) - t4) /
                  t6;
              have t2 := t3 * t9;
              have t1 := t3 * t8;
              have t0 := t3 * t7;
              have s3 := p.2.2.2.set t16 (p.2.2.2.get t16 - t2);
              have s4 := s3.set t11 (s3.get t11 - t0);
              have s := s4.set t13 (s4.get t13 - t1);
              (p.1 + t2, p.2.1 + t0, p.2.2.1 + t1, s);
          ((p.2.2.2.set t17 p.1).set t14 p.2.1).set t12 p.2.2.1;
      Loop.range 0 (N * 3) (q.2.1, q.2.2) fun k s =>
        have v := PackedArray.get s.2 k + dt * (r.get k - PackedArray.get s.2 k);
        (PackedArray.set s.1 k (PackedArray.get s.1 k + dt * v), PackedArray.set s.2 k v))
```

## s18: `float_lets`, `loop_fuse`, `cse_lets`

The guard's loop nest and the force's have the same bounds and read only the positions, so `loop_fuse` pairs them at both levels, and `cse_lets` replaces the guard's `r²` by `t6`. One pass over the pairs computes the force and the flag.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  Loop.range 0 n (true, pos, vel) fun x q =>
    have w :=
      Loop.range 0 N (PackedArray.zero F64 (3 * N), true) fun i p =>
        have t17 := 3 * i;
        have t14 := t17 + 1;
        have t12 := t17 + 2;
        have c0 := PackedArray.get q.2.1 t17;
        have c1 := PackedArray.get q.2.1 t12;
        have c2 := PackedArray.get q.2.1 t14;
        have w :=
          Loop.range (i + 1) N ((p.1.get t17, p.1.get t14, p.1.get t12, p.1), p.2) fun i_1 p =>
            have t16 := 3 * i_1;
            have t15 := N * i + i_1;
            have t13 := t16 + 2;
            have t11 := t16 + 1;
            have t10 := PackedArray.get σ t15;
            have t9 := c0 - PackedArray.get q.2.1 t16;
            have t8 := c1 - PackedArray.get q.2.1 t13;
            have t7 := c2 - PackedArray.get q.2.1 t11;
            have t6 := t9 * t9 + t7 * t7 + t8 * t8;
            have t5 := t10 * t10 / t6;
            have t4 := t5 * t5 * t5;
            have t3 :=
              F64.ofUInt64 4627448617123184640 * PackedArray.get ε t15 *
                  (F64.ofUInt64 4611686018427387904 * (t4 * t4) - t4) /
                t6;
            have t2 := t3 * t9;
            have t1 := t3 * t8;
            have t0 := t3 * t7;
            have s3 := p.1.2.2.2.set t16 (p.1.2.2.2.get t16 - t2);
            have s4 := s3.set t11 (s3.get t11 - t0);
            have s := s4.set t13 (s4.get t13 - t1);
            ((p.1.1 + t2, p.1.2.1 + t0, p.1.2.2.1 + t1, s), p.2 && t6.une (Flt.zero false));
        have p := w.1;
        (((p.2.2.2.set t17 p.1).set t14 p.2.1).set t12 p.2.2.1, w.2);
    have r := w.1;
    (q.1 && w.2,
      Loop.range 0 (N * 3) (q.2.1, q.2.2) fun k s =>
        have v := PackedArray.get s.2 k + dt * (r.get k - PackedArray.get s.2 k);
        (PackedArray.set s.1 k (PackedArray.get s.1 k + dt * v), PackedArray.set s.2 k v))
```

## s19: `reuse_buffer`

The force array, created from zeros in each step, becomes part of the time loop's state, cleared at the start of each step by a loop of zero stores.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  (Loop.range 0 n ((true, pos, vel), PackedArray.zero F64 (3 * N)) fun i p =>
      have w :=
        Loop.range 0 N (Loop.range 0 (3 * N) p.2 fun k b => PackedArray.set b k (F64.ofUInt64 0), true) fun i p_1 =>
          have t17 := 3 * i;
          have t14 := t17 + 1;
          have t12 := t17 + 2;
          have c0 := PackedArray.get p.1.2.1 t17;
          have c1 := PackedArray.get p.1.2.1 t12;
          have c2 := PackedArray.get p.1.2.1 t14;
          have w :=
            Loop.range (i + 1) N ((p_1.1.get t17, p_1.1.get t14, p_1.1.get t12, p_1.1), p_1.2) fun i_1 p_2 =>
              have t16 := 3 * i_1;
              have t15 := N * i + i_1;
              have t13 := t16 + 2;
              have t11 := t16 + 1;
              have t10 := PackedArray.get σ t15;
              have t9 := c0 - PackedArray.get p.1.2.1 t16;
              have t8 := c1 - PackedArray.get p.1.2.1 t13;
              have t7 := c2 - PackedArray.get p.1.2.1 t11;
              have t6 := t9 * t9 + t7 * t7 + t8 * t8;
              have t5 := t10 * t10 / t6;
              have t4 := t5 * t5 * t5;
              have t3 :=
                F64.ofUInt64 4627448617123184640 * PackedArray.get ε t15 *
                    (F64.ofUInt64 4611686018427387904 * (t4 * t4) - t4) /
                  t6;
              have t2 := t3 * t9;
              have t1 := t3 * t8;
              have t0 := t3 * t7;
              have s3 := p_2.1.2.2.2.set t16 (p_2.1.2.2.2.get t16 - t2);
              have s4 := s3.set t11 (s3.get t11 - t0);
              have s := s4.set t13 (s4.get t13 - t1);
              ((p_2.1.1 + t2, p_2.1.2.1 + t0, p_2.1.2.2.1 + t1, s), p_2.2 && t6.une (Flt.zero false));
          have p := w.1;
          (((p.2.2.2.set t17 p.1).set t14 p.2.1).set t12 p.2.2.1, w.2);
      (have r := w.1;
        (p.1.1 && w.2,
          Loop.range 0 (N * 3) (p.1.2.1, p.1.2.2) fun k s =>
            have v := PackedArray.get s.2 k + dt * (r.get k - PackedArray.get s.2 k);
            (PackedArray.set s.1 k (PackedArray.get s.1 k + dt * v), PackedArray.set s.2 k v)),
        w.1)).1
```

## s20: `fn_to_mem`

Arrays become `ByteArray` buffers with `read` and `write`; `↑pos` is `pos`'s buffer. The tuple result is read back componentwise from one `let`.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  let m :=
    (Loop.range 0 n ((true, ↑pos, ↑vel), ByteArray.zeros (8 * (3 * N))) fun i pb =>
        let wb :=
          Loop.range 0 N (Loop.range 0 (3 * N) pb.2 fun k bb => bb.write (8 * k) (F64.ofUInt64 0), true) fun i pb_1 =>
            let t17 := 3 * i;
            let t14 := t17 + 1;
            let t12 := t17 + 2;
            let c0 := pb.1.2.1.read F64 (8 * t17);
            let c1 := pb.1.2.1.read F64 (8 * t12);
            let c2 := pb.1.2.1.read F64 (8 * t14);
            let wb :=
              Loop.range (i + 1) N
                ((pb_1.1.read F64 (8 * t17), pb_1.1.read F64 (8 * t14), pb_1.1.read F64 (8 * t12), pb_1.1), pb_1.2)
                fun i_1 pb_2 =>
                let t16 := 3 * i_1;
                let t15 := N * i + i_1;
                let t13 := t16 + 2;
                let t11 := t16 + 1;
                let t10 := (↑σ).read F64 (8 * t15);
                let t9 := c0 - pb.1.2.1.read F64 (8 * t16);
                let t8 := c1 - pb.1.2.1.read F64 (8 * t13);
                let t7 := c2 - pb.1.2.1.read F64 (8 * t11);
                let t6 := t9 * t9 + t7 * t7 + t8 * t8;
                let t5 := t10 * t10 / t6;
                let t4 := t5 * t5 * t5;
                let t3 :=
                  F64.ofUInt64 4627448617123184640 * (↑ε).read F64 (8 * t15) *
                      (F64.ofUInt64 4611686018427387904 * (t4 * t4) - t4) /
                    t6;
                let t2 := t3 * t9;
                let t1 := t3 * t8;
                let t0 := t3 * t7;
                let s3b := pb_2.1.2.2.2.write (8 * t16) (pb_2.1.2.2.2.read F64 (8 * t16) - t2);
                let s4b := s3b.write (8 * t11) (s3b.read F64 (8 * t11) - t0);
                let sb := s4b.write (8 * t13) (s4b.read F64 (8 * t13) - t1);
                ((pb_2.1.1 + t2, pb_2.1.2.1 + t0, pb_2.1.2.2.1 + t1, sb), pb_2.2 && t6.une (Flt.zero false));
            let pb := wb.1;
            (((pb.2.2.2.write (8 * t17) pb.1).write (8 * t14) pb.2.1).write (8 * t12) pb.2.2.1, wb.2);
        (let rb := wb.1;
          (pb.1.1 && wb.2,
            Loop.range 0 (N * 3) pb.1.2 fun k sb =>
              let v := sb.2.read (Flt 11 52) (8 * k) + dt * (rb.read F64 (8 * k) - sb.2.read (Flt 11 52) (8 * k));
              (sb.1.write (8 * k) (sb.1.read (Flt 11 52) (8 * k) + dt * v), sb.2.write (8 * k) v)),
          wb.1)).1;
  (m.1, PackedArray.ofBuf (3 * N) m.2.1, PackedArray.ofBuf (3 * N) m.2.2)
```

## s21: `nat_to_u64`

Indices and bounds become `UInt64`, with the bounds proven from the preconditions by `discharge_bounds`; `read` and `write` become `load` and `store`.

## s22: `float_lets`, `bind_loops`

Each loop nested in a value gets its own `let`, so the translator lowers lets and loops only: the force buffer's clearing loop out of the force loop's initial state, and the update loop out of the step's result tuple.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  let m :=
    let n_1 := N.toUInt64;
    let n := n.toUInt64;
    let w :=
      Loop.rangeU64 0 n ((true, ↑pos, ↑vel), ByteArray.zeros (8 * (3 * N))) fun i pb =>
        let w := Loop.rangeU64 0 (3 * n_1) pb.2 fun k bb => bb.store (8 * k) (F64.ofUInt64 0);
        let wb :=
          Loop.rangeU64 0 n_1 (w, true) fun i pb_1 =>
            let t17 := 3 * i;
            let t14 := t17 + 1;
            let t12 := t17 + 2;
            let c0 := pb.1.2.1.load F64 (8 * t17);
            let c1 := pb.1.2.1.load F64 (8 * t12);
            let c2 := pb.1.2.1.load F64 (8 * t14);
            let wb :=
              Loop.rangeU64 (i + 1) n_1
                ((pb_1.1.load F64 (8 * t17), pb_1.1.load F64 (8 * t14), pb_1.1.load F64 (8 * t12), pb_1.1), pb_1.2)
                fun i_1 pb_2 =>
                let t16 := 3 * i_1;
                let t15 := n_1 * i + i_1;
                let t13 := t16 + 2;
                let t11 := t16 + 1;
                let t10 := (↑σ).load F64 (8 * t15);
                let t9 := c0 - pb.1.2.1.load F64 (8 * t16);
                let t8 := c1 - pb.1.2.1.load F64 (8 * t13);
                let t7 := c2 - pb.1.2.1.load F64 (8 * t11);
                let t6 := t9 * t9 + t7 * t7 + t8 * t8;
                let t5 := t10 * t10 / t6;
                let t4 := t5 * t5 * t5;
                let t3 :=
                  F64.ofUInt64 4627448617123184640 * (↑ε).load F64 (8 * t15) *
                      (F64.ofUInt64 4611686018427387904 * (t4 * t4) - t4) /
                    t6;
                let t2 := t3 * t9;
                let t1 := t3 * t8;
                let t0 := t3 * t7;
                let s3b := pb_2.1.2.2.2.store (8 * t16) (pb_2.1.2.2.2.load F64 (8 * t16) - t2);
                let s4b := s3b.store (8 * t11) (s3b.load F64 (8 * t11) - t0);
                let sb := s4b.store (8 * t13) (s4b.load F64 (8 * t13) - t1);
                ((pb_2.1.1 + t2, pb_2.1.2.1 + t0, pb_2.1.2.2.1 + t1, sb), pb_2.2 && t6.une (Flt.zero false));
            let pb := wb.1;
            (((pb.2.2.2.store (8 * t17) pb.1).store (8 * t14) pb.2.1).store (8 * t12) pb.2.2.1, wb.2);
        let rb := wb.1;
        let w :=
          Loop.rangeU64 0 (n_1 * 3) pb.1.2 fun k sb =>
            let v := sb.2.load (Flt 11 52) (8 * k) + dt * (rb.load F64 (8 * k) - sb.2.load (Flt 11 52) (8 * k));
            (sb.1.store (8 * k) (sb.1.load (Flt 11 52) (8 * k) + dt * v), sb.2.store (8 * k) v);
        ((pb.1.1 && wb.2, w), wb.1);
    w.1;
  (m.1, PackedArray.ofBuf (3 * N) m.2.1, PackedArray.ofBuf (3 * N) m.2.2)
```

## s23: `plato_lower`

The kernel becomes the LLVM function `newton_forward.s23.llvm`. `σ` and `ε` are read-only blocks 0 and 1. The positions, velocities and force scratch are written blocks 2, 3 and 4, starting from `↑pos`, `↑vel` and zeros, so the inputs `pos` and `vel` get no read block of their own. The function returns the flag as an `i1`, and the stage reads the positions and velocities back from blocks 2 and 3. `newton_forward.s23.eq : s22 = s23` is checked by the kernel.

```lean
fun N _h σ ε pos vel n _hn dt _hdt =>
  let n_1 := N.toUInt64;
  let n := n.toUInt64;
  let r :=
    LLVM.run newton_forward.s23.llvm [↑σ, ↑ε, ↑pos, ↑vel, ByteArray.zeros (8 * (3 * N))]
      [LLVM.Val.f64 dt, LLVM.Val.i64 n_1, LLVM.Val.i64 n, LLVM.Val.ptr 0 0, LLVM.Val.ptr 1 0, LLVM.Val.ptr 2 0,
        LLVM.Val.ptr 3 0, LLVM.Val.ptr 4 0];
  (LLVM.resultI1 r, PackedArray.ofBuf (3 * N) (LLVM.resultBuf 2 r), PackedArray.ofBuf (3 * N) (LLVM.resultBuf 3 r))
```

The LLVM function. Every buffer is a `noalias` pointer argument, `%a3` and `%a4` read, `%a5` to `%a7` written. Each loop header's `phi`s carry the counter, the scalar state and every earlier value the loop reads; the force loop's inner header carries the three slots `%r39`–`%r41` and the flag `%r42`.

```llvm
define i1 @newton_forward(double %a0, i64 %a1, i64 %a2, ptr noalias %a3, ptr noalias %a4, ptr noalias %a5, ptr noalias %a6, ptr noalias %a7) {
bb0:
  br label %bb1

bb1:
  %r0 = phi i64 [ 0, %bb0 ], [ %r155, %bb15 ]
  %r1 = phi i1 [ true, %bb0 ], [ %r154, %bb15 ]
  %r2 = icmp ult i64 %r0, %a2
  br i1 %r2, label %bb2, label %bb3

bb2:
  %r3 = mul i64 3, %a1
  br label %bb4

bb3:
  ret i1 %r1

bb4:
  %r4 = phi i64 [ 0, %bb2 ], [ %r12, %bb5 ]
  %r5 = phi i64 [ %r0, %bb2 ], [ %r5, %bb5 ]
  %r6 = phi i1 [ %r1, %bb2 ], [ %r6, %bb5 ]
  %r7 = phi i64 [ %r3, %bb2 ], [ %r7, %bb5 ]
  %r8 = icmp ult i64 %r4, %r7
  br i1 %r8, label %bb5, label %bb6

bb5:
  %r9 = mul i64 8, %r4
  %r10 = getelementptr i8, ptr %a7, i64 %r9
  store double 0x0000000000000000, ptr %r10, align 1
  %r12 = add i64 %r4, 1
  br label %bb4

bb6:
  br label %bb7

bb7:
  %r13 = phi i64 [ 0, %bb6 ], [ %r57, %bb12 ]
  %r14 = phi i1 [ true, %bb6 ], [ %r42, %bb12 ]
  %r15 = phi i64 [ %r5, %bb6 ], [ %r45, %bb12 ]
  %r16 = phi i1 [ %r6, %bb6 ], [ %r46, %bb12 ]
  %r17 = phi i64 [ %r7, %bb6 ], [ %r47, %bb12 ]
  %r18 = icmp ult i64 %r13, %a1
  br i1 %r18, label %bb8, label %bb9

bb8:
  %r19 = mul i64 3, %r13
  %r20 = add i64 %r19, 1
  %r21 = add i64 %r19, 2
  %r22 = mul i64 8, %r19
  %r23 = getelementptr i8, ptr %a5, i64 %r22
  %r24 = load double, ptr %r23, align 1
  %r25 = mul i64 8, %r21
  %r26 = getelementptr i8, ptr %a5, i64 %r25
  %r27 = load double, ptr %r26, align 1
  %r28 = mul i64 8, %r20
  %r29 = getelementptr i8, ptr %a5, i64 %r28
  %r30 = load double, ptr %r29, align 1
  %r31 = add i64 %r13, 1
  %r32 = getelementptr i8, ptr %a7, i64 %r22
  %r33 = load double, ptr %r32, align 1
  %r34 = getelementptr i8, ptr %a7, i64 %r28
  %r35 = load double, ptr %r34, align 1
  %r36 = getelementptr i8, ptr %a7, i64 %r25
  %r37 = load double, ptr %r36, align 1
  br label %bb10

bb9:
  %r129 = mul i64 %a1, 3
  br label %bb13

bb10:
  %r38 = phi i64 [ %r31, %bb8 ], [ %r122, %bb11 ]
  %r39 = phi double [ %r33, %bb8 ], [ %r102, %bb11 ]
  %r40 = phi double [ %r35, %bb8 ], [ %r103, %bb11 ]
  %r41 = phi double [ %r37, %bb8 ], [ %r104, %bb11 ]
  %r42 = phi i1 [ %r14, %bb8 ], [ %r121, %bb11 ]
  %r43 = phi i64 [ %r13, %bb8 ], [ %r43, %bb11 ]
  %r44 = phi i1 [ %r14, %bb8 ], [ %r44, %bb11 ]
  %r45 = phi i64 [ %r15, %bb8 ], [ %r45, %bb11 ]
  %r46 = phi i1 [ %r16, %bb8 ], [ %r46, %bb11 ]
  %r47 = phi i64 [ %r17, %bb8 ], [ %r47, %bb11 ]
  %r48 = phi i64 [ %r19, %bb8 ], [ %r48, %bb11 ]
  %r49 = phi i64 [ %r20, %bb8 ], [ %r49, %bb11 ]
  %r50 = phi i64 [ %r21, %bb8 ], [ %r50, %bb11 ]
  %r51 = phi i64 [ %r22, %bb8 ], [ %r51, %bb11 ]
  %r52 = phi double [ %r24, %bb8 ], [ %r52, %bb11 ]
  %r53 = phi i64 [ %r25, %bb8 ], [ %r53, %bb11 ]
  %r54 = phi double [ %r27, %bb8 ], [ %r54, %bb11 ]
  %r55 = phi i64 [ %r28, %bb8 ], [ %r55, %bb11 ]
  %r56 = phi double [ %r30, %bb8 ], [ %r56, %bb11 ]
  %r57 = phi i64 [ %r31, %bb8 ], [ %r57, %bb11 ]
  %r58 = phi double [ %r33, %bb8 ], [ %r58, %bb11 ]
  %r59 = phi double [ %r35, %bb8 ], [ %r59, %bb11 ]
  %r60 = phi double [ %r37, %bb8 ], [ %r60, %bb11 ]
  %r61 = icmp ult i64 %r38, %a1
  br i1 %r61, label %bb11, label %bb12

bb11:
  %r62 = mul i64 3, %r38
  %r63 = mul i64 %a1, %r43
  %r64 = add i64 %r63, %r38
  %r65 = add i64 %r62, 2
  %r66 = add i64 %r62, 1
  %r67 = mul i64 8, %r64
  %r68 = getelementptr i8, ptr %a3, i64 %r67
  %r69 = load double, ptr %r68, align 1
  %r70 = mul i64 8, %r62
  %r71 = getelementptr i8, ptr %a5, i64 %r70
  %r72 = load double, ptr %r71, align 1
  %r73 = fsub double %r52, %r72
  %r74 = mul i64 8, %r65
  %r75 = getelementptr i8, ptr %a5, i64 %r74
  %r76 = load double, ptr %r75, align 1
  %r77 = fsub double %r54, %r76
  %r78 = mul i64 8, %r66
  %r79 = getelementptr i8, ptr %a5, i64 %r78
  %r80 = load double, ptr %r79, align 1
  %r81 = fsub double %r56, %r80
  %r82 = fmul double %r73, %r73
  %r83 = fmul double %r81, %r81
  %r84 = fadd double %r82, %r83
  %r85 = fmul double %r77, %r77
  %r86 = fadd double %r84, %r85
  %r87 = fmul double %r69, %r69
  %r88 = fdiv double %r87, %r86
  %r89 = fmul double %r88, %r88
  %r90 = fmul double %r89, %r88
  %r91 = getelementptr i8, ptr %a4, i64 %r67
  %r92 = load double, ptr %r91, align 1
  %r93 = fmul double 0x4038000000000000, %r92
  %r94 = fmul double %r90, %r90
  %r95 = fmul double 0x4000000000000000, %r94
  %r96 = fsub double %r95, %r90
  %r97 = fmul double %r93, %r96
  %r98 = fdiv double %r97, %r86
  %r99 = fmul double %r98, %r73
  %r100 = fmul double %r98, %r77
  %r101 = fmul double %r98, %r81
  %r102 = fadd double %r39, %r99
  %r103 = fadd double %r40, %r101
  %r104 = fadd double %r41, %r100
  %r105 = getelementptr i8, ptr %a7, i64 %r70
  %r106 = load double, ptr %r105, align 1
  %r107 = fsub double %r106, %r99
  %r108 = getelementptr i8, ptr %a7, i64 %r70
  store double %r107, ptr %r108, align 1
  %r110 = getelementptr i8, ptr %a7, i64 %r78
  %r111 = load double, ptr %r110, align 1
  %r112 = fsub double %r111, %r101
  %r113 = getelementptr i8, ptr %a7, i64 %r78
  store double %r112, ptr %r113, align 1
  %r115 = getelementptr i8, ptr %a7, i64 %r74
  %r116 = load double, ptr %r115, align 1
  %r117 = fsub double %r116, %r100
  %r118 = getelementptr i8, ptr %a7, i64 %r74
  store double %r117, ptr %r118, align 1
  %r120 = fcmp une double %r86, 0x0000000000000000
  %r121 = and i1 %r42, %r120
  %r122 = add i64 %r38, 1
  br label %bb10

bb12:
  %r123 = getelementptr i8, ptr %a7, i64 %r51
  store double %r39, ptr %r123, align 1
  %r125 = getelementptr i8, ptr %a7, i64 %r55
  store double %r40, ptr %r125, align 1
  %r127 = getelementptr i8, ptr %a7, i64 %r53
  store double %r41, ptr %r127, align 1
  br label %bb7

bb13:
  %r130 = phi i64 [ 0, %bb9 ], [ %r153, %bb14 ]
  %r131 = phi i64 [ %r15, %bb9 ], [ %r131, %bb14 ]
  %r132 = phi i1 [ %r16, %bb9 ], [ %r132, %bb14 ]
  %r133 = phi i64 [ %r17, %bb9 ], [ %r133, %bb14 ]
  %r134 = phi i1 [ %r14, %bb9 ], [ %r134, %bb14 ]
  %r135 = phi i64 [ %r129, %bb9 ], [ %r135, %bb14 ]
  %r136 = icmp ult i64 %r130, %r135
  br i1 %r136, label %bb14, label %bb15

bb14:
  %r137 = mul i64 8, %r130
  %r138 = getelementptr i8, ptr %a6, i64 %r137
  %r139 = load double, ptr %r138, align 1
  %r140 = getelementptr i8, ptr %a7, i64 %r137
  %r141 = load double, ptr %r140, align 1
  %r142 = fsub double %r141, %r139
  %r143 = fmul double %a0, %r142
  %r144 = fadd double %r139, %r143
  %r145 = getelementptr i8, ptr %a5, i64 %r137
  %r146 = load double, ptr %r145, align 1
  %r147 = fmul double %a0, %r144
  %r148 = fadd double %r146, %r147
  %r149 = getelementptr i8, ptr %a5, i64 %r137
  store double %r148, ptr %r149, align 1
  %r151 = getelementptr i8, ptr %a6, i64 %r137
  store double %r144, ptr %r151, align 1
  %r153 = add i64 %r130, 1
  br label %bb13

bb15:
  %r154 = and i1 %r132, %r134
  %r155 = add i64 %r131, 1
  br label %bb1
}
```

## `plato_native`

`newton_forward_compiled` equals s23 by `rfl` and runs the native code: `plato_native` replaces `LLVM.run` by the runtime call, which passes `σ` and `ε` as read buffers and the other three as written buffers, each copied unless Lean holds the only reference. It checks that the buffers the LLVM function stores to are its last three pointer parameters. `#plato_report newton_forward_compiled` lists the two `Limit` uses, the 32 `Round64` places, the three preconditions, and the axioms `propext`, `Classical.choice`, `Quot.sound`.
