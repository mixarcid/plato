# Example compilation: `lj_pair_U` from spec to LLVM

`lj_pair_U` from [lj.lean](../examples/lj.lean) through every stage of its compilation in [lj_pair_U.lean](../examples/lj_pair_U.lean). Each stage is a Lean definition `lj_pair_U.sN`, shown here as `#print` shows it. Transformation names refer to [TRANSFORMATIONS.md](TRANSFORMATIONS.md).

## Summary

| Stage | Step | Status |
|---|---|---|
| s0 | source (`plato_start`) | |
| s1 | `inline lj_pair_U` | exact |
| s2 | `even_pow_of_norm` | exact |
| s3 | `norm_sq_expand` | exact |
| s4 | `pow_to_mul`, `let_intro` | exact |
| s5 | `restrict_to_floats` | exact |
| s6 | `vec_to_scalars` | exact |
| s7 | `Round64`, 16 places | **approximation** |
| s8 | `real_to_float`, `const_exact` | exact |
| s9 | `lower_op`: one LLVM block | exact |
| `lj_pair_U_compiled` | `plato_native`: runs JIT-compiled native code | exact (`rfl`) |

The one approximation is `Round64`. Stages s0 to s4 work over the reals, where every rewrite is exact. `lj_pair_U_compiled.cert` chains every step from s0; `#plato_report lj_pair_U_compiled` lists the 16 `Round64` places and the axioms `propext`, `Classical.choice`, `Quot.sound`.

## The real stages

```lean
def lj_pair_U.s0 : ℝ → ℝ → (ℝ^3) → (ℝ^3) → ℝ :=
fun σ ε p1 p2 => lj_pair_U σ ε p1 p2

def lj_pair_U.s1 : ℝ → ℝ → (ℝ^3) → (ℝ^3) → ℝ :=
fun σ ε p1 p2 => 4 * ε * ((σ / ‖p1 - p2‖) ^ 12 - (σ / ‖p1 - p2‖) ^ 6)

def lj_pair_U.s2 : ℝ → ℝ → (ℝ^3) → (ℝ^3) → ℝ :=
fun σ ε p1 p2 => 4 * ε * ((σ ^ 2 / ‖p1 - p2‖ ^ 2) ^ 6 - (σ ^ 2 / ‖p1 - p2‖ ^ 2) ^ 3)

def lj_pair_U.s3 : ℝ → ℝ → (ℝ^3) → (ℝ^3) → ℝ :=
fun σ ε p1 p2 =>
  4 * ε *
    ((σ ^ 2 / ((p1.ofLp 0 - p2.ofLp 0) ^ 2 + (p1.ofLp 1 - p2.ofLp 1) ^ 2 + (p1.ofLp 2 - p2.ofLp 2) ^ 2)) ^ 6 -
      (σ ^ 2 / ((p1.ofLp 0 - p2.ofLp 0) ^ 2 + (p1.ofLp 1 - p2.ofLp 1) ^ 2 + (p1.ofLp 2 - p2.ofLp 2) ^ 2)) ^ 3)

def lj_pair_U.s4 : ℝ → ℝ → (ℝ^3) → (ℝ^3) → ℝ :=
fun σ ε p1 p2 =>
  let t4 := p1.ofLp 2 - p2.ofLp 2;
  let t3 := p1.ofLp 0 - p2.ofLp 0;
  let t2 := p1.ofLp 1 - p2.ofLp 1;
  let t1 := σ * σ / (t3 * t3 + t2 * t2 + t4 * t4);
  let t0 := t1 * t1 * t1;
  4 * ε * (t0 * t0 - t0)
```

## Floats

s5 changes the inputs to eight Float64 values read as reals, and s6 reads the vector components off:

```lean
def lj_pair_U.s6 : F64 → F64 → F64 → F64 → F64 → F64 → F64 → F64 → ℝ :=
fun σ ε x1 y1 z1 x2 y2 z2 =>
  let t4 := Flt.toReal z1 - Flt.toReal z2;
  let t3 := Flt.toReal x1 - Flt.toReal x2;
  let t2 := Flt.toReal y1 - Flt.toReal y2;
  let t1 := Flt.toReal σ * Flt.toReal σ / (t3 * t3 + t2 * t2 + t4 * t4);
  let t0 := t1 * t1 * t1;
  4 * Flt.toReal ε * (t0 * t0 - t0)
```

s7 rounds each of the 16 operations, innermost first, one recorded `Round64` step each:

```lean
def lj_pair_U.s7 : F64 → F64 → F64 → F64 → F64 → F64 → F64 → F64 → ℝ :=
fun σ ε x1 y1 z1 x2 y2 z2 =>
  let t4 := Flt.rnd 11 52 (Flt.toReal z1 - Flt.toReal z2);
  let t3 := Flt.rnd 11 52 (Flt.toReal x1 - Flt.toReal x2);
  let t2 := Flt.rnd 11 52 (Flt.toReal y1 - Flt.toReal y2);
  let t1 :=
    Flt.rnd 11 52
      (Flt.rnd 11 52 (Flt.toReal σ * Flt.toReal σ) /
        Flt.rnd 11 52 (Flt.rnd 11 52 (Flt.rnd 11 52 (t3 * t3) + Flt.rnd 11 52 (t2 * t2)) + Flt.rnd 11 52 (t4 * t4)));
  let t0 := Flt.rnd 11 52 (Flt.rnd 11 52 (t1 * t1) * t1);
  Flt.rnd 11 52 (Flt.rnd 11 52 (4 * Flt.toReal ε) * Flt.rnd 11 52 (Flt.rnd 11 52 (t0 * t0) - t0))
```

s8 folds each rounded operation into the float operation; `4` is the exact constant with bits `0x4010000000000000`. Its view reads the result back as a real:

```lean
def lj_pair_U.s8 : F64 → F64 → F64 → F64 → F64 → F64 → F64 → F64 → Flt 11 52 :=
fun σ ε x1 y1 z1 x2 y2 z2 =>
  let t4 := z1 - z2;
  let t3 := x1 - x2;
  let t2 := y1 - y2;
  let t1 := σ * σ / (t3 * t3 + t2 * t2 + t4 * t4);
  let t0 := t1 * t1 * t1;
  F64.ofUInt64 4616189618054758400 * ε * (t0 * t0 - t0)
```

## LLVM

s9 is the call of the LLVM program `lj_pair_U.s9.llvm` through the LLVM semantics; `lj_pair_U.s9.eq : lj_pair_U.s8 = lj_pair_U.s9` is checked by the kernel running the interpreter on symbolic arguments.

```lean
def lj_pair_U.s9 : F64 → F64 → F64 → F64 → F64 → F64 → F64 → F64 → Flt 11 52 :=
fun σ ε x1 y1 z1 x2 y2 z2 =>
  LLVM.resultF64
    (LLVM.call lj_pair_U.s9.llvm
      [LLVM.Val.f64 σ, LLVM.Val.f64 ε, LLVM.Val.f64 x1, LLVM.Val.f64 y1, LLVM.Val.f64 z1, LLVM.Val.f64 x2,
        LLVM.Val.f64 y2, LLVM.Val.f64 z2]
      1)
```

The printed program, `#eval IO.print lj_pair_U.s9.llvm.print`:

```llvm
define double @lj_pair_U(double %a0, double %a1, double %a2, double %a3, double %a4, double %a5, double %a6, double %a7) {
bb0:
  %r0 = fsub double %a4, %a7
  %r1 = fsub double %a2, %a5
  %r2 = fsub double %a3, %a6
  %r3 = fmul double %a0, %a0
  %r4 = fmul double %r1, %r1
  %r5 = fmul double %r2, %r2
  %r6 = fadd double %r4, %r5
  %r7 = fmul double %r0, %r0
  %r8 = fadd double %r6, %r7
  %r9 = fdiv double %r3, %r8
  %r10 = fmul double %r9, %r9
  %r11 = fmul double %r10, %r9
  %r12 = fmul double 0x4010000000000000, %a1
  %r13 = fmul double %r11, %r11
  %r14 = fsub double %r13, %r11
  %r15 = fmul double %r12, %r14
  ret double %r15
}
```

## The compiled function

```lean
plato_native lj_pair_U_compiled := lj_pair_U.s9

#eval lj_pair_U_compiled (.ofFloat 1) (.ofFloat 1) (.ofFloat 0) (.ofFloat 0) (.ofFloat 0)
  (.ofFloat 1.1) (.ofFloat 0.2) (.ofFloat (-0.3))   -- -0.971513
```

`lj_pair_U_compiled` equals `lj_pair_U.s9` by `rfl` and runs, through `implemented_by`, the program above plus an entry point that reads the arguments' bits from an array (`lj_pair_U_compiled.llvmText`), JIT-compiled by clang on first call. It performs the same float operations in the same order as the Rust baseline [lj_pair_u](../examples/rust/src/lib.rs), and the results agree bit for bit.
