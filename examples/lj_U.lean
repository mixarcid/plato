import Plato
import «lj»

open Plato

plato_start lj_U.s0 := fun N => @lj_U N

plato_stage lj_U.s1 := lj_U.s0 by unfold lj_U lj_pair_U; zeta

plato_stage lj_U.s2 := lj_U.s1 by
  simp only [even_pow_of_norm _ _ (by decide : Even 12), even_pow_of_norm _ _ (by decide : Even 6),
    Nat.reduceDiv]

plato_stage lj_U.s3 := lj_U.s2 by simp only [norm_sq_expand, PiLp.sub_apply]

plato_stage lj_U.s4 := lj_U.s3 by simp only [powToMul]

plato_restrict lj_U.s5 := lj_U.s4 via fun (N : ℕ) (_h : 16 * (N * N) + 24 * N < 2 ^ 64)
    (σ ε : F64Array (N * N)) (pos : F64Array (3 * N)) =>
  lj_U.s4 N (fun i j => (σ.get (N * ↑i + ↑j)).toReal) (fun i j => (ε.get (N * ↑i + ↑j)).toReal)
    (fun i => !₂[(pos.get (3 * ↑i)).toReal, (pos.get (3 * ↑i + 1)).toReal,
      (pos.get (3 * ↑i + 2)).toReal])

plato_stage lj_U.s6 := lj_U.s5 by
  simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

plato_stage lj_U.s7 := lj_U.s6 by simp only [sumToLoop]

plato_stage lj_U.s8 := lj_U.s7 by simp only [Loop.accumulator_thread]

plato_stage lj_U.s9 := lj_U.s8 by enter [4, i, acc, 4, j, acc]; let_intro

plato_stage lj_U.s10 := lj_U.s9 by hoist_invariant

plato_approx lj_U.s11 := lj_U.s10 by round64

plato_fold lj_U.s12 := lj_U.s11

plato_stage lj_U.s13 := lj_U.s12 by fn_to_mem
plato_stage lj_U.s14 := lj_U.s13 by nat_to_u64
