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

#print axioms lj_F.s5.cert
