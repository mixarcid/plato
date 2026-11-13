# Example compilation: `lj_U` from spec to LLVM

`lj_U` from [lj.lean](../examples/lj.lean) through every stage of its compilation, naming each transformation or approximation and showing the function after each one. Transformation names refer to [TRANSFORMATIONS.md](TRANSFORMATIONS.md).

This is the intended compilation. `lj_U` does not compile yet, and the Lean shows the shape of each stage, not checked code.

## Summary

| Stage | Step | Status |
|---|---|---|
| 0 | source | |
| 1 | `inline lj_pair_U` | exact |
| 2 | `even_pow_of_norm` | exact |
| 3 | `norm_sq_expand` | exact |
| 4 | `pow_to_mul`, `let_intro` | exact |
| 5 | `sum_to_loop`, `filtered_sum_to_bounds` | exact |
| 6 | `accumulator_thread` | exact |
| 7 | `hoist_invariant` | exact |
| 8a | `restrict_to_floats` | exact |
| 8b | `Round64`, 17 places | **approximation** |
| 8c | `real_to_float` folding, `const_exact` | exact |
| 9 | `fn_to_mem`, `layout_static` | exact, given the buffer holds the data |
| 10 | `nat_to_u64`, `let_intro`, `discharge_bounds` | exact, given the data fits in memory |
| 11 | lowering to LLVM | exact |

The one approximation is `Round64`. Stages 0 to 7 work over the reals, where every rewrite is exact.

The target is this Rust function, which stage 11 matches operation for operation:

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

## Stage 0: source

```lean
noncomputable def lj_pair_U (σ ε : ℝ) (p1 p2 : ℝ^3) : ℝ :=
  let r := ‖p1 - p2‖
  4 * ε * ((σ / r)^12 - (σ / r)^6)

noncomputable def lj_U (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N) : ℝ :=
  ∑ i, ∑ j with i < j, lj_pair_U (σ i j) (ε i j) (pos i) (pos j)
```

## Stage 1: `inline lj_pair_U` (exact)

Replaces the call by the body of `lj_pair_U`.

```lean
def lj_U.s1 (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N) : ℝ :=
  ∑ i, ∑ j with i < j,
    let r := ‖pos i - pos j‖
    4 * ε i j * ((σ i j / r)^12 - (σ i j / r)^6)
```

Proof: by unfolding the definition.

## Stage 2: `even_pow_of_norm` (exact)

Both powers of `σ / r` are even, so they can be written with `r^2` and the square root inside the norm disappears. With `s2 = σ^2 / r^2`: `(σ/r)^6 = s2^3` and `(σ/r)^12 = (s2^3)^2`.

```lean
def lj_U.s2 (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N) : ℝ :=
  ∑ i, ∑ j with i < j,
    let r2 := ‖pos i - pos j‖^2
    let s2 := (σ i j)^2 / r2
    let s6 := s2^3
    4 * ε i j * (s6^2 - s6)
```

Proof: `(a / b)^2 = a^2 / b^2` and `(x^m)^n = x^(m*n)`. No condition on `r` is needed; with Lean's convention that division by zero gives zero, both sides are 0 when `r = 0`.

## Stage 3: `norm_sq_expand` (exact)

The squared norm of a vector in ℝ^3 is the sum of its squared components.

```lean
def lj_U.s3 (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N) : ℝ :=
  ∑ i, ∑ j with i < j,
    let r2 := (pos i 0 - pos j 0)^2 + (pos i 1 - pos j 1)^2 + (pos i 2 - pos j 2)^2
    let s2 := (σ i j)^2 / r2
    let s6 := s2^3
    4 * ε i j * (s6^2 - s6)
```

Proof: the definition of the Euclidean norm as the square root of a sum of squares, the square of a square root of a nonnegative number, and expanding a sum over `Fin 3` into three terms.

## Stage 4: `pow_to_mul` and `let_intro` (exact)

Small powers become multiplications, and repeated subexpressions get names.

```lean
def lj_U.s4 (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N) : ℝ :=
  ∑ i, ∑ j with i < j,
    let dx := pos i 0 - pos j 0
    let dy := pos i 1 - pos j 1
    let dz := pos i 2 - pos j 2
    let r2 := dx * dx + dy * dy + dz * dz
    let s  := σ i j
    let s2 := s * s / r2
    let s6 := s2 * s2 * s2
    4 * ε i j * (s6 * s6 - s6)
```

Proof: `x^2 = x * x`, `x^3 = x * x * x`, and `let` is transparent.

From here on, the loop body is abbreviated where it does not change. Write `pair σ ε pos i j` for the eight lines above.

## Stage 5: `sum_to_loop` and `filtered_sum_to_bounds` (exact)

The outer sum becomes a loop over `i` from 0 to `N`. The inner sum over `j` with `i < j` becomes a loop from `i + 1` to `N`, with no test.

`Loop.range lo hi init body` runs `body` for each index from `lo` up to `hi - 1` in order, threading a state. At this stage the index is a natural number that carries its bounds, so it can be used as a `Fin N`.

```lean
def lj_U.s5 (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N) : ℝ :=
  Loop.range 0 N (0 : ℝ) fun i acc =>
    acc + Loop.range (i + 1) N (0 : ℝ) fun j acc' =>
      acc' + pair σ ε pos i j
```

Proof: a sum over a finite set equals a left-to-right fold over the indices in order; the indices `j : Fin N` with `i < j` are exactly `i + 1, …, N - 1`.

## Stage 6: `accumulator_thread` (exact)

The inner loop no longer sums from zero and then adds to `acc`. It starts from `acc`. This is the single running total that the Rust code has.

```lean
def lj_U.s6 (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N) : ℝ :=
  Loop.range 0 N (0 : ℝ) fun i acc =>
    Loop.range (i + 1) N acc fun j acc =>
      acc + pair σ ε pos i j
```

Proof: associativity of real addition, by induction on the loop. This step changes the order of additions, which is why it is done over the reals and not over floats.

## Stage 7: `hoist_invariant` (exact)

The coordinates of particle `i` do not depend on `j`, so they are read once per outer iteration.

```lean
def lj_U.s7 (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N) : ℝ :=
  Loop.range 0 N (0 : ℝ) fun i acc =>
    let xi := pos i 0
    let yi := pos i 1
    let zi := pos i 2
    Loop.range (i + 1) N acc fun j acc =>
      let dx := xi - pos j 0
      let dy := yi - pos j 1
      let dz := zi - pos j 2
      let r2 := dx * dx + dy * dy + dz * dz
      let s  := σ i j
      let s2 := s * s / r2
      let s6 := s2 * s2 * s2
      acc + 4 * ε i j * (s6 * s6 - s6)
```

Proof: `let` is transparent.

**The real-number part ends here.** The chain so far is one proven equality, `lj_U = lj_U.s7`.

## Stage 8a: `restrict_to_floats` (exact)

The compiled function will receive Float64 inputs. This step specializes stage 7 to inputs that are floats read as reals. `F64.toReal` is the real value of a float. Nothing is approximated: the function is the same, applied to fewer inputs.

```lean
def lj_U.s8a (σ ε : Fin N → Fin N → F64) (pos : Fin N → Fin 3 → F64) : ℝ :=
  Loop.range 0 N (0 : ℝ) fun i acc =>
    let xi := (pos i 0).toReal
    let yi := (pos i 1).toReal
    let zi := (pos i 2).toReal
    Loop.range (i + 1) N acc fun j acc =>
      let dx := xi - (pos j 0).toReal
      let dy := yi - (pos j 1).toReal
      let dz := zi - (pos j 2).toReal
      let r2 := dx * dx + dy * dy + dz * dz
      let s  := (σ i j).toReal
      let s2 := s * s / r2
      let s6 := s2 * s2 * s2
      acc + 4 * (ε i j).toReal * (s6 * s6 - s6)
```

Statement: `lj_U.s7 (toReal ∘ σ) (toReal ∘ ε) (toReal ∘ pos) = lj_U.s8a σ ε pos`, by unfolding.

## Stage 8b: `Round64`, applied at 17 places (approximation)

Write `rnd x` for `x` rounded to the nearest Float64 and read back as a real. The rule `Round64` permits replacing any real `x` by `rnd x`. It is applied once at each of the 17 arithmetic operations in the text.

```lean
def lj_U.s8b (σ ε : Fin N → Fin N → F64) (pos : Fin N → Fin 3 → F64) : ℝ :=
  Loop.range 0 N (0 : ℝ) fun i acc =>
    let xi := (pos i 0).toReal
    let yi := (pos i 1).toReal
    let zi := (pos i 2).toReal
    Loop.range (i + 1) N acc fun j acc =>
      let dx := rnd (xi - (pos j 0).toReal)
      let dy := rnd (yi - (pos j 1).toReal)
      let dz := rnd (zi - (pos j 2).toReal)
      let r2 := rnd (rnd (rnd (dx * dx) + rnd (dy * dy)) + rnd (dz * dz))
      let s  := (σ i j).toReal
      let s2 := rnd (rnd (s * s) / r2)
      let s6 := rnd (rnd (s2 * s2) * s2)
      rnd (acc + rnd (rnd (4 * (ε i j).toReal) * rnd (rnd (s6 * s6) - s6)))
```

This is the only unproven step in the compilation. The certificate records 17 approximation steps, each with its place in the term.

## Stage 8c: `real_to_float` folding and `const_exact` (exact)

In the float model, a float operation is defined as the real operation followed by rounding. So `rnd (a.toReal + b.toReal)` is `(a + b).toReal` by definition, and the same for the other operations. Working from the leaves upward, every `rnd` is absorbed and `toReal` moves to the outside. The literals `4` and `0` are exactly representable, so they become float constants.

```lean
def lj_U.s8 (σ ε : Fin N → Fin N → F64) (pos : Fin N → Fin 3 → F64) : F64 :=
  Loop.range 0 N (0 : F64) fun i acc =>
    let xi := pos i 0
    let yi := pos i 1
    let zi := pos i 2
    Loop.range (i + 1) N acc fun j acc =>
      let dx := xi - pos j 0
      let dy := yi - pos j 1
      let dz := zi - pos j 2
      let r2 := dx * dx + dy * dy + dz * dz
      let s  := σ i j
      let s2 := s * s / r2
      let s6 := s2 * s2 * s2
      acc + 4 * ε i j * (s6 * s6 - s6)
```

Statement: `lj_U.s8b σ ε pos = (lj_U.s8 σ ε pos).toReal`. All arithmetic is now Float64 arithmetic.

## Stage 9: `fn_to_mem` and `layout_static` (exact, given the buffer holds the data)

The three inputs become regions of the memory buffer, and each use becomes a read. An 8-byte element `k` of an array at offset `off` is at address `off + 8 * k`. Positions are stored as `x y z x y z …`, so coordinate `c` of particle `i` is element `3 * i + c`. The matrices are stored row by row, so entry `(i, j)` is element `N * i + j`.

Addresses are still natural numbers here. `mem.readF64 a` reads eight bytes at address `a` as a Float64.

```lean
def lj_U.s9 (N σOff εOff pOff : ℕ) (mem : Mem) : F64 :=
  Loop.range 0 N (0 : F64) fun i acc =>
    let xi := mem.readF64 (pOff + 8 * (3 * i))
    let yi := mem.readF64 (pOff + 8 * (3 * i + 1))
    let zi := mem.readF64 (pOff + 8 * (3 * i + 2))
    Loop.range (i + 1) N acc fun j acc =>
      let dx := xi - mem.readF64 (pOff + 8 * (3 * j))
      let dy := yi - mem.readF64 (pOff + 8 * (3 * j + 1))
      let dz := zi - mem.readF64 (pOff + 8 * (3 * j + 2))
      let r2 := dx * dx + dy * dy + dz * dz
      let s  := mem.readF64 (σOff + 8 * (N * i + j))
      let s2 := s * s / r2
      let s6 := s2 * s2 * s2
      acc + 4 * mem.readF64 (εOff + 8 * (N * i + j)) * (s6 * s6 - s6)
```

Statement: `lj_U.s8 σ ε pos = lj_U.s9 N σOff εOff pOff mem`, given `Holds`:

```lean
structure Holds (mem : Mem) (N σOff εOff pOff : ℕ)
    (σ ε : Fin N → Fin N → F64) (pos : Fin N → Fin 3 → F64) : Prop where
  σ_at   : ∀ i j, mem.readF64 (σOff + 8 * (N * i + j)) = σ i j
  ε_at   : ∀ i j, mem.readF64 (εOff + 8 * (N * i + j)) = ε i j
  pos_at : ∀ i c, mem.readF64 (pOff + 8 * (3 * i + c)) = pos i c
  fits   : σOff + 8 * N * N ≤ mem.size ∧ εOff + 8 * N * N ≤ mem.size ∧ pOff + 24 * N ≤ mem.size
```

The `encode` function of the final wrapper builds a buffer for which `Holds` is true: `σ` at offset 0, `ε` at `8 * N * N`, `pos` at `16 * N * N`.

## Stage 10: `nat_to_u64`, `let_intro`, `discharge_bounds` (exact, given the data fits in memory)

Loop counters and address arithmetic become `UInt64`. The shared matrix offset gets a name. Each read becomes the Base read `loadF64`, which takes a proof that the address is in bounds; those proofs are omitted from the display. This is a Base term.

```lean
def lj_U.s10 (N σOff εOff pOff : UInt64) (mem : Mem) : F64 :=
  Loop.rangeU64 0 N (0 : F64) fun i acc =>
    let i3 := 3 * i
    let xi := mem.loadF64 (pOff + 8 * i3)
    let yi := mem.loadF64 (pOff + 8 * (i3 + 1))
    let zi := mem.loadF64 (pOff + 8 * (i3 + 2))
    Loop.rangeU64 (i + 1) N acc fun j acc =>
      let j3 := 3 * j
      let dx := xi - mem.loadF64 (pOff + 8 * j3)
      let dy := yi - mem.loadF64 (pOff + 8 * (j3 + 1))
      let dz := zi - mem.loadF64 (pOff + 8 * (j3 + 2))
      let r2 := dx * dx + dy * dy + dz * dz
      let o  := 8 * (N * i + j)
      let s  := mem.loadF64 (σOff + o)
      let e  := mem.loadF64 (εOff + o)
      let s2 := s * s / r2
      let s6 := s2 * s2 * s2
      acc + 4 * e * (s6 * s6 - s6)
```

Statement: `lj_U.s9 N σOff εOff pOff mem = lj_U.s10 N σOff εOff pOff mem` (with the natural numbers converted), given the `fits` condition and `mem.size < 2^64`. Those two facts bound every index and address below 2^64, so no `UInt64` operation wraps, and they give the in-bounds proof for every read.

## Stage 11: lowering to LLVM (exact)

The translator walks the Base term and produces an LLVM function, using one lemma per construct: each `let` of an operation becomes an instruction, each read becomes an address computation and a `load`, and each `Loop.rangeU64` becomes a head block that carries the counter and the state, a body, and an exit.

```llvm
define double @lj_U(i64 %N, i64 %sOff, i64 %eOff, i64 %pOff, ptr %mem) {
entry:
  br label %outer.head

outer.head:
  %i      = phi i64    [ 0, %entry ],   [ %i.next, %outer.latch ]
  %acc    = phi double [ 0.0, %entry ], [ %acc.in, %outer.latch ]
  %i.lt   = icmp ult i64 %i, %N
  br i1 %i.lt, label %outer.body, label %exit

outer.body:
  %i3     = mul i64 3, %i
  %xi.o   = mul i64 8, %i3
  %xi.a   = add i64 %pOff, %xi.o
  %xi.p   = getelementptr i8, ptr %mem, i64 %xi.a
  %xi     = load double, ptr %xi.p, align 1
  %i3.1   = add i64 %i3, 1
  %yi.o   = mul i64 8, %i3.1
  %yi.a   = add i64 %pOff, %yi.o
  %yi.p   = getelementptr i8, ptr %mem, i64 %yi.a
  %yi     = load double, ptr %yi.p, align 1
  %i3.2   = add i64 %i3, 2
  %zi.o   = mul i64 8, %i3.2
  %zi.a   = add i64 %pOff, %zi.o
  %zi.p   = getelementptr i8, ptr %mem, i64 %zi.a
  %zi     = load double, ptr %zi.p, align 1
  %j.0    = add i64 %i, 1
  br label %inner.head

inner.head:
  %j      = phi i64    [ %j.0, %outer.body ], [ %j.next, %inner.body ]
  %acc.in = phi double [ %acc, %outer.body ], [ %acc.next, %inner.body ]
  %j.lt   = icmp ult i64 %j, %N
  br i1 %j.lt, label %inner.body, label %outer.latch

inner.body:
  %j3     = mul i64 3, %j
  %xj.o   = mul i64 8, %j3
  %xj.a   = add i64 %pOff, %xj.o
  %xj.p   = getelementptr i8, ptr %mem, i64 %xj.a
  %xj     = load double, ptr %xj.p, align 1
  %dx     = fsub double %xi, %xj
  %j3.1   = add i64 %j3, 1
  %yj.o   = mul i64 8, %j3.1
  %yj.a   = add i64 %pOff, %yj.o
  %yj.p   = getelementptr i8, ptr %mem, i64 %yj.a
  %yj     = load double, ptr %yj.p, align 1
  %dy     = fsub double %yi, %yj
  %j3.2   = add i64 %j3, 2
  %zj.o   = mul i64 8, %j3.2
  %zj.a   = add i64 %pOff, %zj.o
  %zj.p   = getelementptr i8, ptr %mem, i64 %zj.a
  %zj     = load double, ptr %zj.p, align 1
  %dz     = fsub double %zi, %zj
  %dx2    = fmul double %dx, %dx
  %dy2    = fmul double %dy, %dy
  %r2.xy  = fadd double %dx2, %dy2
  %dz2    = fmul double %dz, %dz
  %r2     = fadd double %r2.xy, %dz2
  %Ni     = mul i64 %N, %i
  %ij     = add i64 %Ni, %j
  %o      = mul i64 8, %ij
  %s.a    = add i64 %sOff, %o
  %s.p    = getelementptr i8, ptr %mem, i64 %s.a
  %s      = load double, ptr %s.p, align 1
  %e.a    = add i64 %eOff, %o
  %e.p    = getelementptr i8, ptr %mem, i64 %e.a
  %e      = load double, ptr %e.p, align 1
  %ss     = fmul double %s, %s
  %s2     = fdiv double %ss, %r2
  %s4     = fmul double %s2, %s2
  %s6     = fmul double %s4, %s2
  %s12    = fmul double %s6, %s6
  %diff   = fsub double %s12, %s6
  %e4     = fmul double 4.0, %e
  %u      = fmul double %e4, %diff
  %acc.next = fadd double %acc.in, %u
  %j.next = add i64 %j, 1
  br label %inner.head

outer.latch:
  %i.next = add i64 %i, 1
  br label %outer.head

exit:
  ret double %acc
}
```

Statement: for every input satisfying the stage 10 conditions, running this function under the LLVM semantics terminates, never gets stuck, and returns `lj_U.s10 N σOff εOff pOff mem`.

This text is printed from the LLVM data type that the proof is about. It is then handed to LLVM's optimizer and code generator, which do the remaining low-level work (for example, replacing the multiplications in the address arithmetic with running offsets).

## The result

The wrapper is an ordinary Lean definition, run through `implemented_by` with the JIT-compiled code:

```lean
def lj_U_compiled (N : ℕ) (σ ε : F64Array (N * N)) (pos : F64Array (3 * N)) : F64 :=
  let mem := Mem.pack σ ε pos                       -- encode: σ at 0, ε at 8N², pos at 16N²
  (LLVM.run ljModule "lj_U" (N, 0, 8 * N * N, 16 * N * N, mem)).ret
```

The certificate for it reads, from top to bottom:

1. `lj_U = lj_U.s7`: proven (stages 1 to 7).
2. `lj_U.s7`, on float inputs read as reals, `= lj_U.s8a`: proven.
3. `lj_U.s8a` to `lj_U.s8b`: 17 uses of `Round64`, each recorded with its place.
4. `lj_U.s8b = (lj_U.s8 …).toReal`: proven.
5. `lj_U.s8 = lj_U_compiled`: proven (stages 9 to 11 and the wrapper), given `16 * N * N + 24 * N < 2^64`.

Trust report for this function:

- approximations: `Round64`, 17 places, all inside the pair loop;
- preconditions: the size bound above;
- the standing items in [what is trusted](SPEC.md#what-is-trusted).

## Things this example shows

- **The order matters.** Stages 2, 6 and 7 would not be valid on floats. Doing them over the reals makes them exact and keeps the approximation down to rounding alone.
- **The float conversion is mostly proven.** Only inserting `rnd` is an approximation. Turning the rounded real expression into float code is an equality by the definition of the float model.
- **Each stage is a readable function.** If the result is slow or wrong, the stage where it went off can be found by reading.
- **Not covered here:** writing to memory, calls between Base functions, conditionals, and IO. Those first appear in rung 3 (forces) and rung 4 (trajectory).
