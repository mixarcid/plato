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
      let t8 := 3 * j;
      let t7 := 3 * i;
      let t6 := N * i + j;
      let t5 := Flt.toReal (σ.get t6);
      let t4 := Flt.toReal (pos.get t7) - Flt.toReal (pos.get t8);
      let t3 := Flt.toReal (pos.get (t7 + 2)) - Flt.toReal (pos.get (t8 + 2));
      let t2 := Flt.toReal (pos.get (t7 + 1)) - Flt.toReal (pos.get (t8 + 1));
      let t1 := t5 * t5 / (t4 * t4 + t2 * t2 + t3 * t3);
      let t0 := t1 * t1 * t1;
      acc + 4 * Flt.toReal (ε.get t6) * (t0 * t0 - t0)
```

## s10: `hoist_invariant`

The reads of atom `i`'s position move out of the inner loop.

```lean
fun N _h σ ε pos =>
  Loop.range 0 N 0 fun i acc =>
    let t7 := 3 * i;
    let c0 := Flt.toReal (pos.get t7);
    let c1 := Flt.toReal (pos.get (t7 + 2));
    let c2 := Flt.toReal (pos.get (t7 + 1));
    Loop.range (i + 1) N acc fun j acc =>
      let t8 := 3 * j;
      let t6 := N * i + j;
      let t5 := Flt.toReal (σ.get t6);
      let t4 := c0 - Flt.toReal (pos.get t8);
      let t3 := c1 - Flt.toReal (pos.get (t8 + 2));
      let t2 := c2 - Flt.toReal (pos.get (t8 + 1));
      let t1 := t5 * t5 / (t4 * t4 + t2 * t2 + t3 * t3);
      let t0 := t1 * t1 * t1;
      acc + 4 * Flt.toReal (ε.get t6) * (t0 * t0 - t0)
```

## s11: `Round64` (approximation)

Every real operation on floats is rounded to Float64, in 17 places. This is the only unproven step, recorded in the certificate.

```lean
    Loop.range (i + 1) N acc fun j acc =>
      …
      let t4 := Flt.rnd 11 52 (c0 - Flt.toReal (pos.get t8));
      let t3 := Flt.rnd 11 52 (c1 - Flt.toReal (pos.get (t8 + 2)));
      let t2 := Flt.rnd 11 52 (c2 - Flt.toReal (pos.get (t8 + 1)));
      let t1 :=
        Flt.rnd 11 52
          (Flt.rnd 11 52 (t5 * t5) /
            Flt.rnd 11 52
              (Flt.rnd 11 52 (Flt.rnd 11 52 (t4 * t4) + Flt.rnd 11 52 (t2 * t2)) + Flt.rnd 11 52 (t3 * t3)));
      let t0 := Flt.rnd 11 52 (Flt.rnd 11 52 (t1 * t1) * t1);
      Flt.rnd 11 52
        (acc + Flt.rnd 11 52 (Flt.rnd 11 52 (4 * Flt.toReal (ε.get t6)) * Flt.rnd 11 52 (Flt.rnd 11 52 (t0 * t0) - t0)))
```

## s12: `real_to_float`

A rounded real operation on floats is the float operation by the definition of the float model, so the function now returns an `F64`. `4` is the constant `0x4010000000000000`.

```lean
fun N _h σ ε pos =>
  Loop.range 0 N (F64.ofUInt64 0) fun i acc =>
    let t7 := 3 * i;
    let c0 := pos.get t7;
    let c1 := pos.get (t7 + 2);
    let c2 := pos.get (t7 + 1);
    Loop.range (i + 1) N acc fun j acc =>
      let t8 := 3 * j;
      let t6 := N * i + j;
      let t5 := σ.get t6;
      let t4 := c0 - pos.get t8;
      let t3 := c1 - pos.get (t8 + 2);
      let t2 := c2 - pos.get (t8 + 1);
      let t1 := t5 * t5 / (t4 * t4 + t2 * t2 + t3 * t3);
      let t0 := t1 * t1 * t1;
      acc + F64.ofUInt64 4616189618054758400 * ε.get t6 * (t0 * t0 - t0)
```

## s13: `fn_to_mem`

The three arrays are packed into one buffer, `σ` at byte 0, `ε` at `8N²` and `pos` at `16N²`, and every read becomes a read of the buffer at a byte offset.

```lean
fun N _h σ ε pos =>
  let mem := Mem.pack [↑σ, ↑ε, ↑pos];
  Loop.range 0 N (F64.ofUInt64 0) fun i acc =>
    let t7 := 3 * i;
    let c0 := mem.readF64 (8 * (N * N) + 8 * (N * N) + 8 * t7);
    …
    Loop.range (i + 1) N acc fun j acc =>
      let t8 := 3 * j;
      let t6 := N * i + j;
      let t5 := mem.readF64 (8 * t6);
      let t4 := c0 - mem.readF64 (8 * (N * N) + 8 * (N * N) + 8 * t8);
      …
      acc + F64.ofUInt64 4616189618054758400 * mem.readF64 (8 * (N * N) + 8 * t6) * (t0 * t0 - t0)
```

## s14: `nat_to_u64`

Loop counters and address arithmetic become `UInt64`, and `readF64` becomes the total `loadF64`. `discharge_bounds` proves no address overflows, from the loop bounds and the size hypothesis.

```lean
fun N _h σ ε pos =>
  let mem := Mem.pack [↑σ, ↑ε, ↑pos];
  let n := N.toUInt64;
  Loop.rangeU64 0 n (F64.ofUInt64 0) fun i acc =>
    let t7 := 3 * i;
    let c0 := mem.loadF64 (8 * (n * n) + 8 * (n * n) + 8 * t7);
    let c1 := mem.loadF64 (8 * (n * n) + 8 * (n * n) + 8 * (t7 + 2));
    let c2 := mem.loadF64 (8 * (n * n) + 8 * (n * n) + 8 * (t7 + 1));
    Loop.rangeU64 (i + 1) n acc fun j acc =>
      let t8 := 3 * j;
      let t6 := n * i + j;
      let t5 := mem.loadF64 (8 * t6);
      let t4 := c0 - mem.loadF64 (8 * (n * n) + 8 * (n * n) + 8 * t8);
      let t3 := c1 - mem.loadF64 (8 * (n * n) + 8 * (n * n) + 8 * (t8 + 2));
      let t2 := c2 - mem.loadF64 (8 * (n * n) + 8 * (n * n) + 8 * (t8 + 1));
      let t1 := t5 * t5 / (t4 * t4 + t2 * t2 + t3 * t3);
      let t0 := t1 * t1 * t1;
      acc + F64.ofUInt64 4616189618054758400 * mem.loadF64 (8 * (n * n) + 8 * t6) * (t0 * t0 - t0)
```

## s15: lowering to LLVM

`plato_lower lj_U.s15 := lj_U.s14 as "lj_U"` defines the LLVM function `lj_U.s15.llvm` and proves the stage equal to running it:

```lean
fun N _h σ ε pos =>
  let mem := Mem.pack [↑σ, ↑ε, ↑pos];
  let n := N.toUInt64;
  resultF64 (run lj_U.s15.llvm mem [Val.i64 n, Val.ptr 0])
```

The printed function. Each loop header carries as `phi`s its counter, its accumulator and every value its body or continuation reads; LLVM's optimizer removes the redundant ones.

```llvm
define double @lj_U(i64 %a0, ptr %a1) {
bb0:
  br label %bb1

bb1:
  %r0 = phi i64 [ 0, %bb0 ], [ %r82, %bb6 ]
  %r1 = phi double [ 0x0000000000000000, %bb0 ], [ %r23, %bb6 ]
  %r2 = icmp ult i64 %r0, %a0
  br i1 %r2, label %bb2, label %bb3

bb2:
  %r3 = mul i64 3, %r0
  %r4 = mul i64 %a0, %a0
  %r5 = mul i64 8, %r4
  %r6 = add i64 %r5, %r5
  %r7 = mul i64 8, %r3
  %r8 = add i64 %r6, %r7
  %r9 = getelementptr i8, ptr %a1, i64 %r8
  %r10 = load double, ptr %r9
  %r11 = add i64 %r3, 2
  %r12 = mul i64 8, %r11
  %r13 = add i64 %r6, %r12
  %r14 = getelementptr i8, ptr %a1, i64 %r13
  %r15 = load double, ptr %r14
  %r16 = add i64 %r3, 1
  %r17 = mul i64 8, %r16
  %r18 = add i64 %r6, %r17
  %r19 = getelementptr i8, ptr %a1, i64 %r18
  %r20 = load double, ptr %r19
  %r21 = add i64 %r0, 1
  br label %bb4

bb3:
  ret double %r1

bb4:
  %r22 = phi i64 [ %r21, %bb2 ], [ %r81, %bb5 ]
  %r23 = phi double [ %r1, %bb2 ], [ %r80, %bb5 ]
  %r24 = phi i64 [ %r0, %bb2 ], [ %r24, %bb5 ]
  %r25 = phi i64 [ %r3, %bb2 ], [ %r25, %bb5 ]
  %r26 = phi i64 [ %r4, %bb2 ], [ %r26, %bb5 ]
  %r27 = phi i64 [ %r5, %bb2 ], [ %r27, %bb5 ]
  %r28 = phi i64 [ %r6, %bb2 ], [ %r28, %bb5 ]
  %r29 = phi i64 [ %r7, %bb2 ], [ %r29, %bb5 ]
  %r30 = phi i64 [ %r8, %bb2 ], [ %r30, %bb5 ]
  %r31 = phi double [ %r10, %bb2 ], [ %r31, %bb5 ]
  %r32 = phi i64 [ %r11, %bb2 ], [ %r32, %bb5 ]
  %r33 = phi i64 [ %r12, %bb2 ], [ %r33, %bb5 ]
  %r34 = phi i64 [ %r13, %bb2 ], [ %r34, %bb5 ]
  %r35 = phi double [ %r15, %bb2 ], [ %r35, %bb5 ]
  %r36 = phi i64 [ %r16, %bb2 ], [ %r36, %bb5 ]
  %r37 = phi i64 [ %r17, %bb2 ], [ %r37, %bb5 ]
  %r38 = phi i64 [ %r18, %bb2 ], [ %r38, %bb5 ]
  %r39 = phi double [ %r20, %bb2 ], [ %r39, %bb5 ]
  %r40 = icmp ult i64 %r22, %a0
  br i1 %r40, label %bb5, label %bb6

bb5:
  %r41 = mul i64 3, %r22
  %r42 = mul i64 %a0, %r24
  %r43 = add i64 %r42, %r22
  %r44 = mul i64 8, %r43
  %r45 = getelementptr i8, ptr %a1, i64 %r44
  %r46 = load double, ptr %r45
  %r47 = mul i64 8, %r41
  %r48 = add i64 %r28, %r47
  %r49 = getelementptr i8, ptr %a1, i64 %r48
  %r50 = load double, ptr %r49
  %r51 = fsub double %r31, %r50
  %r52 = add i64 %r41, 2
  %r53 = mul i64 8, %r52
  %r54 = add i64 %r28, %r53
  %r55 = getelementptr i8, ptr %a1, i64 %r54
  %r56 = load double, ptr %r55
  %r57 = fsub double %r35, %r56
  %r58 = add i64 %r41, 1
  %r59 = mul i64 8, %r58
  %r60 = add i64 %r28, %r59
  %r61 = getelementptr i8, ptr %a1, i64 %r60
  %r62 = load double, ptr %r61
  %r63 = fsub double %r39, %r62
  %r64 = fmul double %r46, %r46
  %r65 = fmul double %r51, %r51
  %r66 = fmul double %r63, %r63
  %r67 = fadd double %r65, %r66
  %r68 = fmul double %r57, %r57
  %r69 = fadd double %r67, %r68
  %r70 = fdiv double %r64, %r69
  %r71 = fmul double %r70, %r70
  %r72 = fmul double %r71, %r70
  %r73 = add i64 %r27, %r44
  %r74 = getelementptr i8, ptr %a1, i64 %r73
  %r75 = load double, ptr %r74
  %r76 = fmul double 0x4010000000000000, %r75
  %r77 = fmul double %r72, %r72
  %r78 = fsub double %r77, %r72
  %r79 = fmul double %r76, %r78
  %r80 = fadd double %r23, %r79
  %r81 = add i64 %r22, 1
  br label %bb4

bb6:
  %r82 = add i64 %r24, 1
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
