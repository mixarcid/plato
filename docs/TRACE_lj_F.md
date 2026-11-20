# Example compilation: `lj_F` from spec to LLVM

`lj_F` from [lj.lean](../examples/lj.lean), minus the gradient of the energy `lj_U`, compiled by the directives in [lj_F.lean](../examples/lj_F.lean). Each stage below is the definition `lj_F.s<k>` that the directive produces, as `#print` shows it. Transformation names refer to [TRANSFORMATIONS.md](TRANSFORMATIONS.md).

Stages s4 to s11 write the pair's force out in full, a few hundred lines each, before `let_intro` shares its subterms; they are shown here with the force abbreviated, and `#print` shows them in full. Later stages are shown in full or with the unchanged part of the inner loop elided (`…`).

## Summary

| Stage | Directive | Transformation | Status |
|---|---|---|---|
| s0 | `plato_start` | source | |
| s1 | `plato_stage` | `inline` | exact |
| s2 | `plato_stage` | `even_pow_of_norm` | exact |
| s3 | `plato_restrict` | distinct particles | exact, on distinct positions |
| s4 | `plato_stage` | `pair_force` (`neg_grad_pair_sum`, `grad_symbolic`) | exact |
| s5 | `plato_stage` | `unflatten_flatten` | exact |
| s6 | `plato_restrict` | to float arrays | exact, on float inputs |
| s7 | `plato_stage` | `single_unflatten3`, `norm_sq_expand` | exact |
| s8 | `plato_stage` | `pow_to_mul` | exact |
| s9 | `plato_view` | `unflatten3` taken off the result | exact, by `rfl` |
| s10 | `plato_stage` | `sum_to_loop`, `filtered_sum_to_bounds` | exact |
| s11 | `plato_stage` | `accumulator_thread` | exact |
| s12 | `plato_stage` | `let_intro` | exact |
| s13 | `plato_stage` | `hoist_invariant` | exact |
| s14 | `plato_stage` | `add_single`, `sub_single` | exact |
| s15 | `plato_approx` | `Round64`, 27 places | **approximation** |
| s16 | `plato_fold` | `real_to_float`, fold of flat states | exact |
| s17 | `plato_stage` | `promote_slots` | exact |
| s18 | `plato_stage` | `fn_to_mem` | exact |
| s19 | `plato_stage` | `nat_to_u64`, `discharge_bounds` | exact, given the size bound |
| s20 | `plato_lower` | `lower_op`, `lower_loop`, `lower_load`, `lower_store` | exact |
| | `plato_native` | JIT-compiled native code | equal by `rfl` |

The one approximation is `Round64`. Stages s1 to s14 work over the reals, where the gradient and every rewrite are exact.

## Rust target

The baseline in [lib.rs](../examples/rust/src/lib.rs). The LLVM of s20 does the same float operations in the same order, so the two agree bit for bit.

```rust
pub fn lj_f(n: usize, sigma: &[f64], eps: &[f64], pos: &[f64], out: &mut [f64]) {
    out.fill(0.0);
    for i in 0..n {
        let (xi, yi, zi) = (pos[3 * i], pos[3 * i + 1], pos[3 * i + 2]);
        let (mut fxi, mut fyi, mut fzi) = (out[3 * i], out[3 * i + 1], out[3 * i + 2]);
        for j in i + 1..n {
            let (dx, dy, dz) = (xi - pos[3 * j], yi - pos[3 * j + 1], zi - pos[3 * j + 2]);
            let r2 = dx * dx + dy * dy + dz * dz;
            let s2 = sigma[n * i + j] * sigma[n * i + j] / r2;
            let s6 = s2 * s2 * s2;
            let c = 24.0 * eps[n * i + j] * (2.0 * (s6 * s6) - s6) / r2;
            let (fx, fy, fz) = (c * dx, c * dy, c * dz);
            fxi += fx; fyi += fy; fzi += fz;
            out[3 * j] -= fx; out[3 * j + 1] -= fy; out[3 * j + 2] -= fz;
        }
        out[3 * i] = fxi; out[3 * i + 1] = fyi; out[3 * i + 2] = fzi;
    }
}
```

(Simplified: the real baseline iterates with slices and `chunks_exact` to avoid bounds checks.)

## s0: source

```lean
fun N σ ε pos a => lj_F σ ε pos a
```

`lj_F σ ε pos = unflatten_pos (-gradient (flatten_U σ ε) (flatten_pos pos))`: the energy is a function of the flattened positions in `EuclideanSpace ℝ (Fin (N * 3))`, and the gradient is read back as points.

## s1: `inline`

Unfolds `lj_F`, the flattenings, `lj_U` and `lj_pair_U`. The energy is `∑ i, ∑ j with i < j, 4 * ε i j * ((σ i j / ‖p i - p j‖) ^ 12 - (σ i j / ‖p i - p j‖) ^ 6)`, with `p = invFun flatten x`.

## s2: `even_pow_of_norm`

The powers become powers of the squared norm, `(σ i j ^ 2 / ‖p i - p j‖ ^ 2) ^ 6 - (…) ^ 3`, so that the pair energy is a function of `‖p i - p j‖ ^ 2`, the form `neg_grad_pair_sum` needs.

## s3: distinct particles

A precondition `(_hd : ∀ i j, i < j → pos i ≠ pos j)` over the reals. The pair energy is differentiable only away from coincident particles.

## s4: `pair_force`

`pair_force _hd using fun i j t => 24 * ε i j * (2 * (σ i j ^ 2 / t) ^ 6 - (σ i j ^ 2 / t) ^ 3) / t` replaces minus the gradient with a sum over pairs of two-entry updates. The coefficient `c` written in the directive chooses the form of the force; its derivative condition is proven by `grad_symbolic`, `field_simp` and `ring`, using `_hd` for the nonzero denominators.

```lean
fun N σ ε pos _hd a =>
  invFun flatten
    (flatten fun k =>
      (∑ i, ∑ j with i < j,
          (Pi.single i (c i j (‖pos i - pos j‖ ^ 2) • (pos i - pos j)) -
           Pi.single j (c i j (‖pos i - pos j‖ ^ 2) • (pos i - pos j)))) k)
    a
```

with `c` the coefficient above and `flatten` the map `fun pos => toLp 2 fun i => (pos i.divNat).ofLp i.modNat`; `#print` shows both written out.

## s5: `unflatten_flatten`

`invFun flatten (flatten F) = F`, so the result is the sum of updates itself:

```lean
fun N σ ε pos _hd a =>
  (∑ i, ∑ j with i < j,
      (Pi.single i (c i j (‖pos i - pos j‖ ^ 2) • (pos i - pos j)) -
       Pi.single j (c i j (‖pos i - pos j‖ ^ 2) • (pos i - pos j)))) a
```

## s6: restrict to float arrays

The inputs become `σ ε : F64Array (N * N)` and `pos : F64Array (3 * N)`, with the size bound `16 * (N * N) + 24 * N < 2 ^ 64` and the float form of distinctness:

```lean
(hd : ∀ i j : Fin N, i < j → ¬ ((pos.get (3 * i)).toReal = (pos.get (3 * j)).toReal ∧ …))
```

which is decidable, so a caller checks it with `if h : … then`. The `via` term builds the real-number arguments (`σ i j = (σ.get (N * i + j)).toReal`, `pos i = pt3 …`) and proves `_hd` from `hd` with `pt3_ne`.

## s7: `single_unflatten3`, `norm_sq_expand`

Each `Pi.single i v` on points becomes `unflatten3` of three updates of a flat function at `3i`, `3i+1`, `3i+2`; `map_sub` and `map_sum` move `unflatten3` outside the sums; norms become `dx * dx + dy * dy + dz * dz`. The body is now `unflatten3 N (∑ i, ∑ j with i < j, …)`.

## s8: `pow_to_mul`

Powers become products: `(σ² / r²) ^ 6` becomes `s6 * s6` with `s6 = s2 * s2 * s2`, written out in full.

## s9: `plato_view`

`plato_view lj_F.s9 := lj_F.s8 as fun N _ _ _ _ _ F => unflatten3 N F` takes `unflatten3` off the result. The stage returns the flat forces, `ℕ → ℝ`, with `unflatten3` in the stage's view.

## s10: `sum_to_loop`

The two sums become nested loops, the inner one from `i + 1` with no test, each summing from `0`:

```lean
fun N _h σ ε pos hd =>
  Loop.range 0 N 0 fun i acc =>
    acc + Loop.range (i + 1) N 0 fun j acc =>
      acc + (Pi.single (3 * i) fx + Pi.single (3 * i + 1) fy + Pi.single (3 * i + 2) fz -
             (Pi.single (3 * j) fx + Pi.single (3 * j + 1) fy + Pi.single (3 * j + 2) fz))
```

with `fx fy fz` the pair's force, written out.

## s11: `accumulator_thread`

The inner loop starts from the outer accumulator instead of `0`, so the state is a single flat function threaded through both loops: `Loop.range (i + 1) N acc fun j acc => acc + …`.

## s12: `let_intro`

Shared subterms of the pair's force are bound once:

```lean
fun N _h σ ε pos hd =>
  Loop.range 0 N 0 fun i acc =>
    Loop.range (i + 1) N acc fun j acc =>
      let t17 := 3 * i;
      let t16 := 3 * j;
      let t15 := N * i + j;
      let t14 := t17 + 1;
      let t13 := t16 + 2;
      let t12 := t17 + 2;
      let t11 := t16 + 1;
      let t10 := Flt.toReal (PackedArray.get σ t15);
      let t9 := Flt.toReal (PackedArray.get pos t17) - Flt.toReal (PackedArray.get pos t16);
      let t8 := Flt.toReal (PackedArray.get pos t12) - Flt.toReal (PackedArray.get pos t13);
      let t7 := Flt.toReal (PackedArray.get pos t14) - Flt.toReal (PackedArray.get pos t11);
      let t6 := t9 * t9 + t7 * t7 + t8 * t8;
      let t5 := t10 * t10 / t6;
      let t4 := t5 * t5 * t5;
      let t3 := 24 * Flt.toReal (PackedArray.get ε t15) * (2 * (t4 * t4) - t4) / t6;
      let t2 := t3 * t9;
      let t1 := t3 * t8;
      let t0 := t3 * t7;
      acc +
        (Pi.single t17 t2 + Pi.single t14 t0 + Pi.single t12 t1 -
          (Pi.single t16 t2 + Pi.single t11 t0 + Pi.single t13 t1))
```

## s13: `hoist_invariant`

Atom `i`'s indices and coordinates move out of the inner loop:

```lean
fun N _h σ ε pos hd =>
  Loop.range 0 N 0 fun i acc =>
    let t17 := 3 * i;
    let t14 := t17 + 1;
    let t12 := t17 + 2;
    let c0 := Flt.toReal (PackedArray.get pos t17);
    let c1 := Flt.toReal (PackedArray.get pos t12);
    let c2 := Flt.toReal (PackedArray.get pos t14);
    Loop.range (i + 1) N acc fun j acc =>
      let t16 := 3 * j;
      let t15 := N * i + j;
      let t13 := t16 + 2;
      let t11 := t16 + 1;
      let t10 := Flt.toReal (PackedArray.get σ t15);
      let t9 := c0 - Flt.toReal (PackedArray.get pos t16);
      let t8 := c1 - Flt.toReal (PackedArray.get pos t13);
      let t7 := c2 - Flt.toReal (PackedArray.get pos t11);
      let t6 := t9 * t9 + t7 * t7 + t8 * t8;
      let t5 := t10 * t10 / t6;
      let t4 := t5 * t5 * t5;
      let t3 := 24 * Flt.toReal (PackedArray.get ε t15) * (2 * (t4 * t4) - t4) / t6;
      let t2 := t3 * t9;
      let t1 := t3 * t8;
      let t0 := t3 * t7;
      acc +
        (Pi.single t17 t2 + Pi.single t14 t0 + Pi.single t12 t1 -
          (Pi.single t16 t2 + Pi.single t11 t0 + Pi.single t13 t1))
```

## s14: `add_single`, `sub_single`

The sum of updates becomes six `Function.update`s, each reading the value it updates. This fixes the order of the additions: atom `i`'s components first, then atom `j`'s.

```lean
fun N _h σ ε pos hd =>
  Loop.range 0 N 0 fun i acc =>
    let t17 := 3 * i;
    let t14 := t17 + 1;
    let t12 := t17 + 2;
    let c0 := Flt.toReal (PackedArray.get pos t17);
    let c1 := Flt.toReal (PackedArray.get pos t12);
    let c2 := Flt.toReal (PackedArray.get pos t14);
    Loop.range (i + 1) N acc fun j acc =>
      …
      let s0 := Function.update acc t17 (acc t17 + t2);
      let s1 := Function.update s0 t14 (s0 t14 + t0);
      let s2 := Function.update s1 t12 (s1 t12 + t1);
      let s3 := Function.update s2 t16 (s2 t16 - t2);
      let s4 := Function.update s3 t11 (s3 t11 - t0);
      Function.update s4 t13 (s4 t13 - t1)
```

## s15: `Round64` (approximation)

Every float operation is rounded, `Flt.rnd 11 52`: 27 places, all inside the inner loop. The inner loop's body:

```lean
      let t9 := Flt.rnd 11 52 (c0 - Flt.toReal (PackedArray.get pos t16));
      let t8 := Flt.rnd 11 52 (c1 - Flt.toReal (PackedArray.get pos t13));
      let t7 := Flt.rnd 11 52 (c2 - Flt.toReal (PackedArray.get pos t11));
      let t6 :=
        Flt.rnd 11 52 (Flt.rnd 11 52 (Flt.rnd 11 52 (t9 * t9) + Flt.rnd 11 52 (t7 * t7)) + Flt.rnd 11 52 (t8 * t8));
      let t5 := Flt.rnd 11 52 (Flt.rnd 11 52 (t10 * t10) / t6);
      let t4 := Flt.rnd 11 52 (Flt.rnd 11 52 (t5 * t5) * t5);
      let t3 :=
        Flt.rnd 11 52
          (Flt.rnd 11 52
              (Flt.rnd 11 52 (24 * Flt.toReal (PackedArray.get ε t15)) *
                Flt.rnd 11 52 (Flt.rnd 11 52 (2 * Flt.rnd 11 52 (t4 * t4)) - t4)) /
            t6);
      let t2 := Flt.rnd 11 52 (t3 * t9);
      let t1 := Flt.rnd 11 52 (t3 * t8);
      let t0 := Flt.rnd 11 52 (t3 * t7);
      let s0 := Function.update acc t17 (Flt.rnd 11 52 (acc t17 + t2));
      let s1 := Function.update s0 t14 (Flt.rnd 11 52 (s0 t14 + t0));
      let s2 := Function.update s1 t12 (Flt.rnd 11 52 (s1 t12 + t1));
      let s3 := Function.update s2 t16 (Flt.rnd 11 52 (s2 t16 - t2));
      let s4 := Function.update s3 t11 (Flt.rnd 11 52 (s3 t11 - t0));
      Function.update s4 t13 (Flt.rnd 11 52 (s4 t13 - t1))
```

## s16: `real_to_float`

The rounded real expression folds to float operations, equal by the definition of the float model. The flat state `ℕ → ℝ` becomes `F64Array (3 * N)` read as reals: `Function.update` of the view at a `k < 3 * N` folds to `out.set k y`, with the bound proven by `omega` from the loop bounds, and the zero function is `PackedArray.zero`. The constants are their bit patterns (`24.0`, `2.0`).

```lean
fun N _h σ ε pos hd =>
  Loop.range 0 N (PackedArray.zero F64 (3 * N)) fun i acc =>
    let t17 := 3 * i;
    let t14 := t17 + 1;
    let t12 := t17 + 2;
    let c0 := PackedArray.get pos t17;
    let c1 := PackedArray.get pos t12;
    let c2 := PackedArray.get pos t14;
    Loop.range (i + 1) N acc fun j acc =>
      let t16 := 3 * j;
      let t15 := N * i + j;
      let t13 := t16 + 2;
      let t11 := t16 + 1;
      let t10 := PackedArray.get σ t15;
      let t9 := c0 - PackedArray.get pos t16;
      let t8 := c1 - PackedArray.get pos t13;
      let t7 := c2 - PackedArray.get pos t11;
      let t6 := t9 * t9 + t7 * t7 + t8 * t8;
      let t5 := t10 * t10 / t6;
      let t4 := t5 * t5 * t5;
      let t3 :=
        F64.ofUInt64 4627448617123184640 * PackedArray.get ε t15 * (F64.ofUInt64 4611686018427387904 * (t4 * t4) - t4) /
          t6;
      let t2 := t3 * t9;
      let t1 := t3 * t8;
      let t0 := t3 * t7;
      let s0 := acc.set t17 (acc.get t17 + t2);
      let s1 := s0.set t14 (s0.get t14 + t0);
      let s2 := s1.set t12 (s1.get t12 + t1);
      let s3 := s2.set t16 (s2.get t16 - t2);
      let s4 := s3.set t11 (s3.get t11 - t0);
      s4.set t13 (s4.get t13 - t1)
```

## s17: `promote_slots`

In the inner loop, `out[3i]`, `out[3i+1]` and `out[3i+2]` are updated at indices that do not depend on `j`. They move into the loop state, which becomes `(fx_i, fy_i, fz_i, out)`, and are written back after the loop. The side conditions, that `3i+c` differs from `3j+c'` for `j > i` and from each other, are proven by `omega`. Without this step LLVM keeps the three values in memory, because it cannot prove `out[3j+c']` never aliases them, and the code runs 10–15% slower than Rust.

```lean
fun N _h σ ε pos hd =>
  Loop.range 0 N (PackedArray.zero F64 (3 * N)) fun i acc =>
    let t17 := 3 * i;
    let t14 := t17 + 1;
    let t12 := t17 + 2;
    let c0 := PackedArray.get pos t17;
    let c1 := PackedArray.get pos t12;
    let c2 := PackedArray.get pos t14;
    let p :=
      Loop.range (i + 1) N (acc.get t17, acc.get t14, acc.get t12, acc) fun j p =>
        let t16 := 3 * j;
        let t15 := N * i + j;
        let t13 := t16 + 2;
        let t11 := t16 + 1;
        let t10 := PackedArray.get σ t15;
        let t9 := c0 - PackedArray.get pos t16;
        let t8 := c1 - PackedArray.get pos t13;
        let t7 := c2 - PackedArray.get pos t11;
        let t6 := t9 * t9 + t7 * t7 + t8 * t8;
        let t5 := t10 * t10 / t6;
        let t4 := t5 * t5 * t5;
        let t3 :=
          F64.ofUInt64 4627448617123184640 * PackedArray.get ε t15 *
              (F64.ofUInt64 4611686018427387904 * (t4 * t4) - t4) /
            t6;
        let t2 := t3 * t9;
        let t1 := t3 * t8;
        let t0 := t3 * t7;
        let s3 := p.2.2.2.set t16 (p.2.2.2.get t16 - t2);
        let s4 := s3.set t11 (s3.get t11 - t0);
        let s := s4.set t13 (s4.get t13 - t1);
        (p.1 + t2, p.2.1 + t0, p.2.2.1 + t1, s);
    ((p.2.2.2.set t17 p.1).set t14 p.2.1).set t12 p.2.2.1
```

## s18: `fn_to_mem`

Arrays become their buffers: `get` and `set` become `ByteArray.read` and `ByteArray.write` at byte offset `8 * k`, and the loop states become their memory forms, the tuple keeping its scalars. The result is read back with `PackedArray.ofBuf`.

```lean
      let pb :=
        Loop.range (i + 1) N (accb.read F64 (8 * t17), accb.read F64 (8 * t14), accb.read F64 (8 * t12), accb)
          fun j pb =>
          …
          let s3b := pb.2.2.2.write (8 * t16) (pb.2.2.2.read F64 (8 * t16) - t2);
          let s4b := s3b.write (8 * t11) (s3b.read F64 (8 * t11) - t0);
          let sb := s4b.write (8 * t13) (s4b.read F64 (8 * t13) - t1);
          (pb.1 + t2, pb.2.1 + t0, pb.2.2.1 + t1, sb);
      ((pb.2.2.2.write (8 * t17) pb.1).write (8 * t14) pb.2.1).write (8 * t12) pb.2.2.1)
```

## s19: `nat_to_u64`

Indices become `UInt64` and loops `Loop.rangeU64`, given the size bound. Reads and writes become `load` and `store`.

```lean
fun N _h σ ε pos hd =>
  let n := N.toUInt64;
  PackedArray.ofBuf (3 * N)
    (Loop.rangeU64 0 n (ByteArray.zeros (8 * (3 * N))) fun i accb =>
      let t17 := 3 * i;
      let t14 := t17 + 1;
      let t12 := t17 + 2;
      let c0 := (↑pos).load F64 (8 * t17);
      let c1 := (↑pos).load F64 (8 * t12);
      let c2 := (↑pos).load F64 (8 * t14);
      let pb :=
        Loop.rangeU64 (i + 1) n (accb.load F64 (8 * t17), accb.load F64 (8 * t14), accb.load F64 (8 * t12), accb)
          fun j pb =>
          let t16 := 3 * j;
          let t15 := n * i + j;
          let t13 := t16 + 2;
          let t11 := t16 + 1;
          let t10 := (↑σ).load F64 (8 * t15);
          let t9 := c0 - (↑pos).load F64 (8 * t16);
          let t8 := c1 - (↑pos).load F64 (8 * t13);
          let t7 := c2 - (↑pos).load F64 (8 * t11);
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
          let s3b := pb.2.2.2.store (8 * t16) (pb.2.2.2.load F64 (8 * t16) - t2);
          let s4b := s3b.store (8 * t11) (s3b.load F64 (8 * t11) - t0);
          let sb := s4b.store (8 * t13) (s4b.load F64 (8 * t13) - t1);
          (pb.1 + t2, pb.2.1 + t0, pb.2.2.1 + t1, sb);
      ((pb.2.2.2.store (8 * t17) pb.1).store (8 * t14) pb.2.1).store (8 * t12) pb.2.2.1)
```

## s20: lowering to LLVM

`plato_lower lj_F.s20 := lj_F.s19 as "lj_F"` defines the LLVM function `lj_F.s20.llvm` and proves the stage equal to running it. The wrapper allocates the output, and the result is read back from the final memory:

```lean
fun N _h σ ε pos hd =>
  let n := N.toUInt64;
  PackedArray.ofBuf (3 * N)
    (LLVM.resultBuf 3
      (LLVM.run lj_F.s20.llvm [↑σ, ↑ε, ↑pos, ByteArray.zeros (8 * (3 * N))]
        [Val.i64 n, Val.ptr 0 0, Val.ptr 1 0, Val.ptr 2 0, Val.ptr 3 0]))
```

The printed function. The inner header `bb4` carries a `phi` for the counter, one for each of atom `i`'s three force components, and one for every value the body or the code after the loop reads; the output buffer `%a4` stays in memory. The write-back after the inner loop is in its exit block `bb6`. LLVM's optimizer removes the redundant `phi`s.

```llvm
define void @lj_F(i64 %a0, ptr noalias %a1, ptr noalias %a2, ptr noalias %a3, ptr noalias %a4) {
bb0:
  br label %bb1

bb1:
  %r0 = phi i64 [ 0, %bb0 ], [ %r35, %bb6 ]
  %r1 = icmp ult i64 %r0, %a0
  br i1 %r1, label %bb2, label %bb3

bb2:
  %r2 = mul i64 3, %r0
  %r3 = add i64 %r2, 1
  %r4 = add i64 %r2, 2
  %r5 = mul i64 8, %r2
  %r6 = getelementptr i8, ptr %a3, i64 %r5
  %r7 = load double, ptr %r6, align 1
  %r8 = mul i64 8, %r4
  %r9 = getelementptr i8, ptr %a3, i64 %r8
  %r10 = load double, ptr %r9, align 1
  %r11 = mul i64 8, %r3
  %r12 = getelementptr i8, ptr %a3, i64 %r11
  %r13 = load double, ptr %r12, align 1
  %r14 = add i64 %r0, 1
  %r15 = getelementptr i8, ptr %a4, i64 %r5
  %r16 = load double, ptr %r15, align 1
  %r17 = getelementptr i8, ptr %a4, i64 %r11
  %r18 = load double, ptr %r17, align 1
  %r19 = getelementptr i8, ptr %a4, i64 %r8
  %r20 = load double, ptr %r19, align 1
  br label %bb4

bb3:
  ret void

bb4:
  %r21 = phi i64 [ %r14, %bb2 ], [ %r98, %bb5 ]
  %r22 = phi double [ %r16, %bb2 ], [ %r95, %bb5 ]
  %r23 = phi double [ %r18, %bb2 ], [ %r96, %bb5 ]
  %r24 = phi double [ %r20, %bb2 ], [ %r97, %bb5 ]
  %r25 = phi i64 [ %r0, %bb2 ], [ %r25, %bb5 ]
  %r26 = phi i64 [ %r2, %bb2 ], [ %r26, %bb5 ]
  %r27 = phi i64 [ %r3, %bb2 ], [ %r27, %bb5 ]
  %r28 = phi i64 [ %r4, %bb2 ], [ %r28, %bb5 ]
  %r29 = phi i64 [ %r5, %bb2 ], [ %r29, %bb5 ]
  %r30 = phi double [ %r7, %bb2 ], [ %r30, %bb5 ]
  %r31 = phi i64 [ %r8, %bb2 ], [ %r31, %bb5 ]
  %r32 = phi double [ %r10, %bb2 ], [ %r32, %bb5 ]
  %r33 = phi i64 [ %r11, %bb2 ], [ %r33, %bb5 ]
  %r34 = phi double [ %r13, %bb2 ], [ %r34, %bb5 ]
  %r35 = phi i64 [ %r14, %bb2 ], [ %r35, %bb5 ]
  %r36 = phi double [ %r16, %bb2 ], [ %r36, %bb5 ]
  %r37 = phi double [ %r18, %bb2 ], [ %r37, %bb5 ]
  %r38 = phi double [ %r20, %bb2 ], [ %r38, %bb5 ]
  %r39 = icmp ult i64 %r21, %a0
  br i1 %r39, label %bb5, label %bb6

bb5:
  %r40 = mul i64 3, %r21
  %r41 = mul i64 %a0, %r25
  %r42 = add i64 %r41, %r21
  %r43 = add i64 %r40, 2
  %r44 = add i64 %r40, 1
  %r45 = mul i64 8, %r42
  %r46 = getelementptr i8, ptr %a1, i64 %r45
  %r47 = load double, ptr %r46, align 1
  %r48 = mul i64 8, %r40
  %r49 = getelementptr i8, ptr %a3, i64 %r48
  %r50 = load double, ptr %r49, align 1
  %r51 = fsub double %r30, %r50
  %r52 = mul i64 8, %r43
  %r53 = getelementptr i8, ptr %a3, i64 %r52
  %r54 = load double, ptr %r53, align 1
  %r55 = fsub double %r32, %r54
  %r56 = mul i64 8, %r44
  %r57 = getelementptr i8, ptr %a3, i64 %r56
  %r58 = load double, ptr %r57, align 1
  %r59 = fsub double %r34, %r58
  %r60 = fmul double %r51, %r51
  %r61 = fmul double %r59, %r59
  %r62 = fadd double %r60, %r61
  %r63 = fmul double %r55, %r55
  %r64 = fadd double %r62, %r63
  %r65 = fmul double %r47, %r47
  %r66 = fdiv double %r65, %r64
  %r67 = fmul double %r66, %r66
  %r68 = fmul double %r67, %r66
  %r69 = getelementptr i8, ptr %a2, i64 %r45
  %r70 = load double, ptr %r69, align 1
  %r71 = fmul double 0x4038000000000000, %r70
  %r72 = fmul double %r68, %r68
  %r73 = fmul double 0x4000000000000000, %r72
  %r74 = fsub double %r73, %r68
  %r75 = fmul double %r71, %r74
  %r76 = fdiv double %r75, %r64
  %r77 = fmul double %r76, %r51
  %r78 = fmul double %r76, %r55
  %r79 = fmul double %r76, %r59
  %r80 = getelementptr i8, ptr %a4, i64 %r48
  %r81 = load double, ptr %r80, align 1
  %r82 = fsub double %r81, %r77
  %r83 = getelementptr i8, ptr %a4, i64 %r48
  store double %r82, ptr %r83, align 1
  %r85 = getelementptr i8, ptr %a4, i64 %r56
  %r86 = load double, ptr %r85, align 1
  %r87 = fsub double %r86, %r79
  %r88 = getelementptr i8, ptr %a4, i64 %r56
  store double %r87, ptr %r88, align 1
  %r90 = getelementptr i8, ptr %a4, i64 %r52
  %r91 = load double, ptr %r90, align 1
  %r92 = fsub double %r91, %r78
  %r93 = getelementptr i8, ptr %a4, i64 %r52
  store double %r92, ptr %r93, align 1
  %r95 = fadd double %r22, %r77
  %r96 = fadd double %r23, %r79
  %r97 = fadd double %r24, %r78
  %r98 = add i64 %r21, 1
  br label %bb4

bb6:
  %r99 = getelementptr i8, ptr %a4, i64 %r29
  store double %r22, ptr %r99, align 1
  %r101 = getelementptr i8, ptr %a4, i64 %r33
  store double %r23, ptr %r101, align 1
  %r103 = getelementptr i8, ptr %a4, i64 %r31
  store double %r24, ptr %r103, align 1
  br label %bb1
}
```

## The result

`plato_native lj_F_compiled := lj_F.s20` defines `lj_F_compiled`, equal to `lj_F.s20` by `rfl`, whose compiled code calls the JIT-compiled `lj_F_entry` through the runtime. `lj_F.test` runs it on two atoms and gets the forces `[1.381999, 0.251272, -0.376909]` and their negation.

The certificate chains every stage's equation from `lj_F` to `lj_F.s20`. Trust report for this function:

- approximations: `Round64`, 27 places, all inside the inner loop;
- preconditions: `16 * (N * N) + 24 * N < 2 ^ 64`, and distinct particles in the float form;
- the standing items in [what is trusted](SPEC.md#what-is-trusted).

## Things this example shows

- **The gradient is computed, not written.** The force comes from differentiating the energy over the reals; the directive only chooses the coefficient's form, and so the order of the float operations.
- **Writes are proven like reads.** The output is a `PackedArray` from s16 on and a buffer from s18; each store's bound is proven from the loop bounds, and the buffer stays in memory through the loops.
- **Performance needed one more exact step.** `promote_slots` keeps atom `i`'s force in registers, which LLVM cannot do by itself because of possible aliasing inside one buffer. With it the code runs at the speed of the Rust baseline, bit for bit the same.
