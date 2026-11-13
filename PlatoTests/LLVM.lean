import Plato.LLVM.Lower

/-! Tests for the LLVM data type: printing, and a straight-line function's meaning by `rfl`. -/

open Plato Plato.LLVM

/-- `(a0 + a1) * 2.0`. -/
def addMul : Func where
  name := "add_mul"
  params := [.f64, .f64]
  retTy := .f64
  blocks := [{ insts := [(0, .fbin .fadd .f64 (.arg 0) (.arg 1)),
                         (1, .fbin .fmul .f64 (.reg 0) (.cF64 0x4000000000000000))],
               term := .ret .f64 (.reg 1) }]

/--
info: define double @add_mul(double %a0, double %a1) {
bb0:
  %r0 = fadd double %a0, %a1
  %r1 = fmul double %r0, 0x4000000000000000
  ret double %r1
}
-/
#guard_msgs in
#eval IO.print addMul.print

example (x y : F64) :
    call addMul [.f64 x, .f64 y] 1 = some (.f64 ((x + y) * F64.ofUInt64 0x4000000000000000)) := rfl

/-! The translator reports the first construct that is not straight-line Base. -/

/-- A stage over reals, which is not Base. -/
noncomputable def realStage (x : ℝ) : ℝ := x * x

/--
error: plato_lower: argument x is not a Float64
-/
#guard_msgs in
plato_lower realStage.lowered := realStage as "real_stage"

/-- A Float64 stage with a `Nat` inside, which is not Base. -/
noncomputable def natStage (x : F64) : F64 := if 2 < 3 then x else x

/--
error: plato_lower: not a straight-line Base term over Float64:
  if 2 < 3 then x else x
-/
#guard_msgs in
plato_lower natStage.lowered := natStage as "nat_stage"
