import Plato
import «lj»

/-!
The compilation of `lj_pair_U` (rung 1), stage by stage. Each stage can be printed with `#print`.
The real-number stages are exact; the inputs then become Float64 values read as reals.
-/

open Plato

plato_start lj_pair_U.s0 := lj_pair_U

/-- `inline`: the body of `lj_pair_U`, with its `let` substituted. -/
plato_stage lj_pair_U.s1 := lj_pair_U.s0 by unfold lj_pair_U; zeta

/-- `even_pow_of_norm`: no square root. -/
plato_stage lj_pair_U.s2 := lj_pair_U.s1 by
  simp only [even_pow_of_norm _ _ (by decide : Even 12), even_pow_of_norm _ _ (by decide : Even 6),
    Nat.reduceDiv]

/-- `norm_sq_expand`: the squared distance as a sum over components. -/
plato_stage lj_pair_U.s3 := lj_pair_U.s2 by simp only [norm_sq_expand, PiLp.sub_apply]

/-- `pow_to_mul` and `let_intro`: multiplications, each repeated value computed once. -/
plato_stage lj_pair_U.s4 := lj_pair_U.s3 by simp only [powToMul]; let_intro

/-- `restrict_to_floats`: the eight inputs are Float64 values, read as reals. -/
plato_restrict lj_pair_U.s5 := lj_pair_U.s4 via fun (σ ε x1 y1 z1 x2 y2 z2 : F64) =>
  lj_pair_U.s4 σ.toReal ε.toReal !₂[x1.toReal, y1.toReal, z1.toReal] !₂[x2.toReal, y2.toReal, z2.toReal]

/-- `vec_to_scalars`: the components of the literal vectors, read off. -/
plato_stage lj_pair_U.s6 := lj_pair_U.s5 by
  simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- `Round64` at each of the 16 arithmetic operations: the only approximation. -/
plato_approx lj_pair_U.s7 := lj_pair_U.s6 by round64

/-- `real_to_float` and `const_exact`: Float64 arithmetic throughout; the result is read as a real
by the view. -/
plato_fold lj_pair_U.s8 := lj_pair_U.s7

/-- `lower_to_llvm`: one LLVM block; the stage calls it through the LLVM semantics. -/
plato_lower lj_pair_U.s9 := lj_pair_U.s8 as "lj_pair_U"

/-- `lj_pair_U`, compiled: equal to `lj_pair_U.s9`, and runs JIT-compiled native code. -/
plato_native lj_pair_U_compiled := lj_pair_U.s9

/-- info: -0.971513 -/
#guard_msgs in
#eval lj_pair_U_compiled (.ofFloat 1) (.ofFloat 1) (.ofFloat 0) (.ofFloat 0) (.ofFloat 0)
  (.ofFloat 1.1) (.ofFloat 0.2) (.ofFloat (-0.3))
