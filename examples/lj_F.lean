import Plato
import «lj»

/-! The compilation of `lj_F`, the forces, from the spec towards LLVM. See `docs/PLAN.md`, rung 3. -/

open Plato

plato_start lj_F.s0 := fun N => @lj_F N

plato_stage lj_F.s1 := lj_F.s0 by
  unfold lj_F flatten_U unflatten_pos flatten_pos lj_U lj_pair_U; zeta

plato_stage lj_F.s2 := lj_F.s1 by
  simp only [even_pow_of_norm _ _ (by decide : Even 12), even_pow_of_norm _ _ (by decide : Even 6),
    Nat.reduceDiv]

plato_restrict lj_F.s3 := lj_F.s2 via fun (N : ℕ) (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N)
    (_hd : ∀ i j : Fin N, i < j → pos i ≠ pos j) => lj_F.s2 N σ ε pos


plato_stage lj_F.s4 := lj_F.s3 by
  pair_force _hd using fun i j t => 24 * ε i j * (2 * (σ i j ^ 2 / t) ^ 6 - (σ i j ^ 2 / t) ^ 3) / t

plato_stage lj_F.s5 := lj_F.s4 by simp only [unflatten_flatten]

plato_restrict lj_F.s6 := lj_F.s5 via fun (N : ℕ) (_h : 16 * (N * N) + 24 * N < 2 ^ 64)
    (σ ε : F64Array (N * N)) (pos : F64Array (3 * N))
    (hd : ∀ i j : Fin N, i < j → ¬ ((pos.get (3 * ↑i)).toReal = (pos.get (3 * ↑j)).toReal ∧
      (pos.get (3 * ↑i + 1)).toReal = (pos.get (3 * ↑j + 1)).toReal ∧
      (pos.get (3 * ↑i + 2)).toReal = (pos.get (3 * ↑j + 2)).toReal)) =>
  lj_F.s5 N (fun i j => (σ.get (N * ↑i + ↑j)).toReal) (fun i j => (ε.get (N * ↑i + ↑j)).toReal)
    (fun i => pt3 (pos.get (3 * ↑i)).toReal (pos.get (3 * ↑i + 1)).toReal
      (pos.get (3 * ↑i + 2)).toReal)
    (by intro i j hij; exact pt3_ne (hd i j hij))

plato_stage lj_F.s7 := lj_F.s6 by
  simp only [single_unflatten3, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt3,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ← map_sub, ← map_sum, norm_sq_expand]

plato_stage lj_F.s8 := lj_F.s7 by simp only [powToMul]

plato_view lj_F.s9 := lj_F.s8 as fun N _ _ _ _ _ F => unflatten3 N F

plato_stage lj_F.s10 := lj_F.s9 by simp only [sumToLoop]

plato_stage lj_F.s11 := lj_F.s10 by simp only [Loop.accumulator_thread]

plato_stage lj_F.s12 := lj_F.s11 by enter [4, i, acc, 4, j, acc]; let_intro

plato_stage lj_F.s13 := lj_F.s12 by hoist_invariant

plato_stage lj_F.s14 := lj_F.s13 by add_single

plato_approx lj_F.s15 := lj_F.s14 by round64

plato_fold lj_F.s16 := lj_F.s15 size 3 * N

plato_stage lj_F.s17 := lj_F.s16 by fn_to_mem


plato_stage lj_F.s18 := lj_F.s17 by nat_to_u64

#print axioms lj_F.s18.cert
