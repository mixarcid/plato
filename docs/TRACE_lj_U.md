# Example compilation: `lj_U` from spec to LLVM

`lj_U` from [lj.lean](../examples/lj.lean), compiled by the directives in [lj_U.lean](../examples/lj_U.lean). Each stage below is the definition `lj_U.s<k>` that the directive produces, as `#print` shows it. Transformation names refer to [TRANSFORMATIONS.md](TRANSFORMATIONS.md).

Stages 2 to 8 repeat large subterms. They are shown here with those subterms named once (`r2`, `q`, …); `#print` shows them in full.

## Summary

| Stage | Directive | Transformation | Status |
|---|---|---|---|
| s0 | `plato_start` | source | |
| s1 | `plato_stage` | `inline` | exact |
| s2 | `plato_stage` | `even_pow_of_norm` | exact |
| s3 | `plato_stage` | `norm_sq_expand` | exact |
| s4 | `plato_stage` | `pow_to_mul` | exact |
| s5 | `plato_restrict` | `restrict` to float arrays | exact, on float inputs |
| s6 | `plato_stage` | `vec_to_scalars` | exact |
| s7 | `plato_stage` | `sum_to_loop` | exact |
| s8 | `plato_stage` | `accumulator_thread` | exact |
| s9 | `plato_stage` | `let_intro` | exact |
| s10 | `plato_stage` | `hoist_invariant` | exact |
| s11 | `plato_approx` | `Round64`, 17 places | **approximation** |
| s12 | `plato_fold` | `real_to_float` | exact |
| s13 | `plato_stage` | `fn_to_mem` | exact |
| s14 | `plato_stage` | `nat_to_u64`, `discharge_bounds` | exact, given the size bound |
| s15 | `plato_lower` | `lower_op`, `lower_loop`, `lower_load` | exact |
| | `plato_native` | JIT-compiled native code | equal by `rfl` |

The one approximation is `Round64`. Stages s1 to s10 work over the reals, where every rewrite is exact.

## Rust target

The baseline in [lib.rs](../examples/rust/src/lib.rs). The LLVM of s15 does the same float operations in the same order, so the two agree bit for bit.

```rust
pub fn lj_u(n: usize, sigma: &[f64], eps: &[f64], pos: &[f64]) -> f64 {
    let mut u = 0.0;
    for i in 0..n {
        let (xi, yi, zi) = (pos[3 * i], pos[3 * i + 1], pos[3 * i + 2]);
        for j in i + 1..n {
            let dx = xi - pos[3 * j];
            let dy = yi - pos[3 * j + 1];
            let dz = zi - pos[3 * j + 2];
            let r2 = dx * dx + dy * dy + dz * dz;
            let s = sigma[n * i + j];
            let s2 = s * s / r2;
            let s6 = s2 * s2 * s2;
            u += 4.0 * eps[n * i + j] * (s6 * s6 - s6);
        }
    }
    u
}
```

## s0: source

```lean
noncomputable def lj_pair_U (σ ε : ℝ) (p1 p2 : ℝ^3) : ℝ :=
  let r := ‖p1 - p2‖
  4 * ε * ((σ / r)^12 - (σ / r)^6)

noncomputable def lj_U (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N) : ℝ :=
  ∑ i, ∑ j with i < j, lj_pair_U (σ i j) (ε i j) (pos i) (pos j)
```

`plato_start lj_U.s0 := fun N => @lj_U N` makes `N` an explicit argument.

## s1: `inline`

```lean
fun N σ ε pos => ∑ i, ∑ j with i < j, 4 * ε i j * ((σ i j / ‖pos i - pos j‖) ^ 12 - (σ i j / ‖pos i - pos j‖) ^ 6)
```

## s2: `even_pow_of_norm`

An even power of a norm becomes a power of the squared norm, which has no square root.

```lean
fun N σ ε pos =>
  ∑ x, ∑ x_1 with x < x_1,
    4 * ε x x_1 * ((σ x x_1 ^ 2 / ‖pos x - pos x_1‖ ^ 2) ^ 6 - (σ x x_1 ^ 2 / ‖pos x - pos x_1‖ ^ 2) ^ 3)
```

## s3: `norm_sq_expand`

The squared norm becomes a sum over the three coordinates. With `r2 := (pos x 0 - pos x_1 0) ^ 2 + (pos x 1 - pos x_1 1) ^ 2 + (pos x 2 - pos x_1 2) ^ 2` (written with `.ofLp` in the print):

```lean
fun N σ ε pos =>
  ∑ x, ∑ x_1 with x < x_1,
    4 * ε x x_1 * ((σ x x_1 ^ 2 / r2) ^ 6 - (σ x x_1 ^ 2 / r2) ^ 3)
```

## s4: `pow_to_mul`

Powers with literal exponents become products. With `d k := pos x k - pos x_1 k` and `q := σ x x_1 * σ x x_1 / (d 0 * d 0 + d 1 * d 1 + d 2 * d 2)`:

```lean
fun N σ ε pos =>
  ∑ x, ∑ x_1 with x < x_1,
    4 * ε x x_1 * (q * q * q * (q * q * q) - q * q * q)
```

## s5: restrict

`plato_restrict` gives the inputs their machine representation: `σ` and `ε` become `F64Array (N * N)` read row-major, `pos` becomes `F64Array (3 * N)`, and the stage takes the size bound `16 * (N * N) + 24 * N < 2 ^ 64` as a hypothesis. Every entry is now `Flt.toReal` of an array read, and each position is the vector `!₂[pos 3i, pos (3i+1), pos (3i+2)]`.

```lean
fun N _h σ ε pos =>
  ∑ x, ∑ x_1 with x < x_1,
    4 * Flt.toReal (ε.get (N * ↑x + ↑x_1)) * (q * q * q * (q * q * q) - q * q * q)
```

where `q` reads `σ.get (N * ↑x + ↑x_1)` and `(!₂[…].ofLp k - !₂[…].ofLp k)` for each coordinate.

## s6: `vec_to_scalars`

The literal vectors are taken apart, so `!₂[a, b, c].ofLp 1` becomes `b`. Now `d k := Flt.toReal (pos.get (3 * ↑x + k)) - Flt.toReal (pos.get (3 * ↑x_1 + k))`, and the body has the same shape as s5.

## s7: `sum_to_loop`

The sums over `Fin N`, the inner one filtered by `x < x_1`, become loops over index bounds.

```lean
fun N _h σ ε pos =>
  Loop.range 0 N 0 fun i acc =>
    acc +
      Loop.range (i + 1) N 0 fun j acc =>
        acc + 4 * Flt.toReal (ε.get (N * i + j)) * (q * q * q * (q * q * q) - q * q * q)
```

## s8: `accumulator_thread`

The inner loop starts from the outer accumulator instead of adding its own sum to it.

```lean
fun N _h σ ε pos =>
  Loop.range 0 N 0 fun i acc =>
    Loop.range (i + 1) N acc fun j acc =>
      acc + 4 * Flt.toReal (ε.get (N * i + j)) * (q * q * q * (q * q * q) - q * q * q)
```

## s9: `let_intro`

Repeated subterms of the inner body are bound once.

```lean
fun N _h σ ε pos =>
  Loop.range 0 N 0 fun i acc =>
    Loop.range (i + 1) N acc fun j acc =>
      let t8 := 3 * i;
      let t7 := 3 * j;
      let t6 := N * i + j;
      let t5 := Flt.toReal (σ.get t6);
      let t4 := Flt.toReal (pos.get t8) - Flt.toReal (pos.get t7);
      let t3 := Flt.toReal (pos.get (t8 + 1)) - Flt.toReal (pos.get (t7 + 1));
      let t2 := Flt.toReal (pos.get (t8 + 2)) - Flt.toReal (pos.get (t7 + 2));
      let t1 := t5 * t5 / (t4 * t4 + t3 * t3 + t2 * t2);
      let t0 := t1 * t1 * t1;
      acc + 4 * Flt.toReal (ε.get t6) * (t0 * t0 - t0)
```

## s10: `hoist_invariant`

The reads of atom `i`'s position move out of the inner loop.

```lean
fun N _h σ ε pos =>
  Loop.range 0 N 0 fun i acc =>
    let t8 := 3 * i;
    let c0 := Flt.toReal (pos.get t8);
    let c1 := Flt.toReal (pos.get (t8 + 1));
    let c2 := Flt.toReal (pos.get (t8 + 2));
    Loop.range (i + 1) N acc fun j acc =>
      let t7 := 3 * j;
      let t6 := N * i + j;
      let t5 := Flt.toReal (σ.get t6);
      let t4 := c0 - Flt.toReal (pos.get t7);
      let t3 := c1 - Flt.toReal (pos.get (t7 + 1));
      let t2 := c2 - Flt.toReal (pos.get (t7 + 2));
      let t1 := t5 * t5 / (t4 * t4 + t3 * t3 + t2 * t2);
      let t0 := t1 * t1 * t1;
      acc + 4 * Flt.toReal (ε.get t6) * (t0 * t0 - t0)
```

## s11: `Round64` (approximation)

Every real operation on floats is rounded to Float64, in 17 places. This is the only unproven step, recorded in the certificate.

```lean
    Loop.range (i + 1) N acc fun j acc =>
      …
      let t4 := Flt.rnd 11 52 (c0 - Flt.toReal (pos.get t7));
      let t3 := Flt.rnd 11 52 (c1 - Flt.toReal (pos.get (t7 + 1)));
      let t2 := Flt.rnd 11 52 (c2 - Flt.toReal (pos.get (t7 + 2)));
      let t1 :=
        Flt.rnd 11 52
          (Flt.rnd 11 52 (t5 * t5) /
            Flt.rnd 11 52
              (Flt.rnd 11 52 (Flt.rnd 11 52 (t4 * t4) + Flt.rnd 11 52 (t3 * t3)) + Flt.rnd 11 52 (t2 * t2)));
      let t0 := Flt.rnd 11 52 (Flt.rnd 11 52 (t1 * t1) * t1);
      Flt.rnd 11 52
        (acc +
          Flt.rnd 11 52
            (Flt.rnd 11 52 (4 * Flt.toReal (ε.get t6)) * Flt.rnd 11 52 (Flt.rnd 11 52 (t0 * t0) - t0)))
```

## s12: `real_to_float`

A rounded real operation on floats is the float operation by the definition of the float model, so the function now returns an `F64`. `4` is the constant `0x4010000000000000`.

```lean
fun N _h σ ε pos =>
  Loop.range 0 N (F64.ofUInt64 0) fun i acc =>
    let t8 := 3 * i;
    let c0 := pos.get t8;
    let c1 := pos.get (t8 + 1);
    let c2 := pos.get (t8 + 2);
    Loop.range (i + 1) N acc fun j acc =>
      let t7 := 3 * j;
      let t6 := N * i + j;
      let t5 := σ.get t6;
      let t4 := c0 - pos.get t7;
      let t3 := c1 - pos.get (t7 + 1);
      let t2 := c2 - pos.get (t7 + 2);
      let t1 := t5 * t5 / (t4 * t4 + t3 * t3 + t2 * t2);
      let t0 := t1 * t1 * t1;
      acc + F64.ofUInt64 4616189618054758400 * ε.get t6 * (t0 * t0 - t0)
```

## s13: `fn_to_mem`

Each array is its own buffer, and every read `x.get k` becomes a read of `x`'s buffer at byte `8 * k`, equal by definition.

```lean
fun N _h σ ε pos =>
  Loop.range 0 N (F64.ofUInt64 0) fun i acc =>
    let t8 := 3 * i;
    let c0 := (↑pos).read F64 (8 * t8);
    let c1 := (↑pos).read F64 (8 * (t8 + 1));
    let c2 := (↑pos).read F64 (8 * (t8 + 2));
    Loop.range (i + 1) N acc fun j acc =>
      let t7 := 3 * j;
      let t6 := N * i + j;
      let t5 := (↑σ).read F64 (8 * t6);
      let t4 := c0 - (↑pos).read F64 (8 * t7);
      let t3 := c1 - (↑pos).read F64 (8 * (t7 + 1));
      let t2 := c2 - (↑pos).read F64 (8 * (t7 + 2));
      let t1 := t5 * t5 / (t4 * t4 + t3 * t3 + t2 * t2);
      let t0 := t1 * t1 * t1;
      acc + F64.ofUInt64 4616189618054758400 * (↑ε).read F64 (8 * t6) * (t0 * t0 - t0)
```

## s14: `nat_to_u64`

Loop counters and address arithmetic become `UInt64`, and each `read` at a natural-number offset becomes a `load` at a `UInt64` offset. `discharge_bounds` proves no address overflows, from the loop bounds and the size hypothesis.

```lean
fun N _h σ ε pos =>
  let n := N.toUInt64;
  Loop.rangeU64 0 n (F64.ofUInt64 0) fun i acc =>
    let t8 := 3 * i;
    let c0 := (↑pos).load F64 (8 * t8);
    let c1 := (↑pos).load F64 (8 * (t8 + 1));
    let c2 := (↑pos).load F64 (8 * (t8 + 2));
    Loop.rangeU64 (i + 1) n acc fun j acc =>
      let t7 := 3 * j;
      let t6 := n * i + j;
      let t5 := (↑σ).load F64 (8 * t6);
      let t4 := c0 - (↑pos).load F64 (8 * t7);
      let t3 := c1 - (↑pos).load F64 (8 * (t7 + 1));
      let t2 := c2 - (↑pos).load F64 (8 * (t7 + 2));
      let t1 := t5 * t5 / (t4 * t4 + t3 * t3 + t2 * t2);
      let t0 := t1 * t1 * t1;
      acc + F64.ofUInt64 4616189618054758400 * (↑ε).load F64 (8 * t6) * (t0 * t0 - t0)
```

## s15: lowering to LLVM

`plato_lower lj_U.s15 := lj_U.s14 as "lj_U"` defines the LLVM function `lj_U.s15.llvm` and proves the stage equal to running it:

```lean
fun N _h σ ε pos =>
  let n := N.toUInt64;
  resultF64 (run lj_U.s15.llvm (Mem.ofList [↑σ, ↑ε, ↑pos]) [Val.i64 n, Val.ptr 0 0, Val.ptr 1 0, Val.ptr 2 0])
```

The printed function. Each loop header carries as `phi`s its counter, its accumulator and every value its body or continuation reads; LLVM's optimizer removes the redundant ones.

```llvm
define double @lj_U(i64 %a0, ptr noalias %a1, ptr noalias %a2, ptr noalias %a3) {
bb0:
  br label %bb1

bb1:
  %r0 = phi i64 [ 0, %bb0 ], [ %r66, %bb6 ]
  %r1 = phi double [ 0x0000000000000000, %bb0 ], [ %r17, %bb6 ]
  %r2 = icmp ult i64 %r0, %a0
  br i1 %r2, label %bb2, label %bb3

bb2:
  %r3 = mul i64 3, %r0
  %r4 = mul i64 8, %r3
  %r5 = getelementptr i8, ptr %a3, i64 %r4
  %r6 = load double, ptr %r5, align 1
  %r7 = add i64 %r3, 1
  %r8 = mul i64 8, %r7
  %r9 = getelementptr i8, ptr %a3, i64 %r8
  %r10 = load double, ptr %r9, align 1
  %r11 = add i64 %r3, 2
  %r12 = mul i64 8, %r11
  %r13 = getelementptr i8, ptr %a3, i64 %r12
  %r14 = load double, ptr %r13, align 1
  %r15 = add i64 %r0, 1
  br label %bb4

bb3:
  ret double %r1

bb4:
  %r16 = phi i64 [ %r15, %bb2 ], [ %r65, %bb5 ]
  %r17 = phi double [ %r1, %bb2 ], [ %r64, %bb5 ]
  %r18 = phi i64 [ %r0, %bb2 ], [ %r18, %bb5 ]
  %r19 = phi i64 [ %r3, %bb2 ], [ %r19, %bb5 ]
  %r20 = phi i64 [ %r4, %bb2 ], [ %r20, %bb5 ]
  %r21 = phi double [ %r6, %bb2 ], [ %r21, %bb5 ]
  %r22 = phi i64 [ %r7, %bb2 ], [ %r22, %bb5 ]
  %r23 = phi i64 [ %r8, %bb2 ], [ %r23, %bb5 ]
  %r24 = phi double [ %r10, %bb2 ], [ %r24, %bb5 ]
  %r25 = phi i64 [ %r11, %bb2 ], [ %r25, %bb5 ]
  %r26 = phi i64 [ %r12, %bb2 ], [ %r26, %bb5 ]
  %r27 = phi double [ %r14, %bb2 ], [ %r27, %bb5 ]
  %r28 = icmp ult i64 %r16, %a0
  br i1 %r28, label %bb5, label %bb6

bb5:
  %r29 = mul i64 3, %r16
  %r30 = mul i64 %a0, %r18
  %r31 = add i64 %r30, %r16
  %r32 = mul i64 8, %r31
  %r33 = getelementptr i8, ptr %a1, i64 %r32
  %r34 = load double, ptr %r33, align 1
  %r35 = mul i64 8, %r29
  %r36 = getelementptr i8, ptr %a3, i64 %r35
  %r37 = load double, ptr %r36, align 1
  %r38 = fsub double %r21, %r37
  %r39 = add i64 %r29, 1
  %r40 = mul i64 8, %r39
  %r41 = getelementptr i8, ptr %a3, i64 %r40
  %r42 = load double, ptr %r41, align 1
  %r43 = fsub double %r24, %r42
  %r44 = add i64 %r29, 2
  %r45 = mul i64 8, %r44
  %r46 = getelementptr i8, ptr %a3, i64 %r45
  %r47 = load double, ptr %r46, align 1
  %r48 = fsub double %r27, %r47
  %r49 = fmul double %r34, %r34
  %r50 = fmul double %r38, %r38
  %r51 = fmul double %r43, %r43
  %r52 = fadd double %r50, %r51
  %r53 = fmul double %r48, %r48
  %r54 = fadd double %r52, %r53
  %r55 = fdiv double %r49, %r54
  %r56 = fmul double %r55, %r55
  %r57 = fmul double %r56, %r55
  %r58 = getelementptr i8, ptr %a2, i64 %r32
  %r59 = load double, ptr %r58, align 1
  %r60 = fmul double 0x4010000000000000, %r59
  %r61 = fmul double %r57, %r57
  %r62 = fsub double %r61, %r57
  %r63 = fmul double %r60, %r62
  %r64 = fadd double %r17, %r63
  %r65 = add i64 %r16, 1
  br label %bb4

bb6:
  %r66 = add i64 %r18, 1
  br label %bb1
}
```

## The result

`plato_native lj_U_compiled := lj_U.s15` defines `lj_U_compiled`, equal to `lj_U.s15` by `rfl`, whose compiled code calls the JIT-compiled `lj_U_entry` through the runtime. `lj_U.test` runs it on two atoms and gets `-0.971513`, the same as `lj_pair_U`.

The certificate chains every stage's equation from `lj_U` to `lj_U.s15`. Trust report for this function:

- approximations: `Round64`, 17 places, all inside the pair loop;
- preconditions: `16 * (N * N) + 24 * N < 2 ^ 64`;
- the standing items in [what is trusted](SPEC.md#what-is-trusted).

## Things this example shows

- **The order matters.** s2, s8 and s10 would not be valid on floats. Doing them over the reals makes them exact and keeps the approximation down to rounding alone.
- **The float conversion is mostly proven.** Only inserting `rnd` is an approximation. Turning the rounded real expression into float code is an equality by the definition of the float model.
- **Each stage is a readable function.** If the result is slow or wrong, the stage where it went off can be found by reading.
- **Not covered here:** writing to memory, calls between Base functions, conditionals, and IO. Those first appear in rung 3 (forces) and rung 4 (trajectory).
