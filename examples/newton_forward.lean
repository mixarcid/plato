import Plato
import «lj»

/-! The compilation of `newton_forward`, the trajectory, from the spec towards LLVM. See
`docs/PLAN.md`, rung 4a. -/

open Plato

/-- Flattening undoes unflattening. -/
theorem flatten_unflatten_pos {N : ℕ} (x : ℝ^(N * 3)) : flatten_pos (unflatten_pos x) = x :=
  flatten_unflatten x

/-- Minus the gradient of the flattened energy is the flattened force. -/
theorem neg_gradient_lj_U {N : ℕ} (σ ε : Fin N → Fin N → ℝ) (x : ℝ^(N * 3)) :
    -gradient (flatten_U (lj_U σ ε)) x = flatten_pos (lj_F σ ε (unflatten_pos x)) := by
  simp only [lj_F, flatten_unflatten_pos]

/-- Unflattening a flat state read as a vector gives its points. -/
theorem unflatten_vecOf {N : ℕ} (a : ℕ → ℝ) :
    unflatten_pos (vecOf (N * 3) a) = fun i : Fin N => pt3 (a (3 * i)) (a (3 * i + 1)) (a (3 * i + 2)) :=
  invFun_vecOf a

plato_start newton_forward.s0 := fun N (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos vel : Positions N)
    (t : ℝ) => newton_forward (lj_U σ ε) pos vel t

plato_restrict newton_forward.s1 := newton_forward.s0 via fun (N : ℕ)
    (_h : 16 * (N * N) + 24 * N < 2 ^ 64) (σ ε : F64Array (N * N)) (pos vel : F64Array (3 * N))
    (n : ℕ) (dt : F64) (_hdt : 0 < dt.toReal) =>
  newton_forward.s0 N (fun i j => (σ.get (N * ↑i + ↑j)).toReal)
    (fun i j => (ε.get (N * ↑i + ↑j)).toReal)
    (fun i => pt3 (pos.get (3 * ↑i)).toReal (pos.get (3 * ↑i + 1)).toReal
      (pos.get (3 * ↑i + 2)).toReal)
    (fun i => pt3 (vel.get (3 * ↑i)).toReal (vel.get (3 * ↑i + 1)).toReal
      (vel.get (3 * ↑i + 2)).toReal)
    (n * dt.toReal)

plato_stage newton_forward.s2 := newton_forward.s1 by
  unfold newton_forward newton_forward_flat NewtonForward; simp only [slope_limit]



plato_limit newton_forward.s3 := newton_forward.s2 at dt.toReal, _hdt by backward, forward

plato_stage newton_forward.s4 := newton_forward.s3 by
  rw [grid_solution_fst (fun x u => -gradient (flatten_U (lj_U
    (fun i j => (σ.get (N * ↑i + ↑j)).toReal) (fun i j => (ε.get (N * ↑i + ↑j)).toReal))) x - u)
    _ _ _hdt]

plato_view newton_forward.s5 := newton_forward.s4 as fun N _ _ _ _ _ _ _ _ x => unflatten_pos x

plato_stage newton_forward.s6 := newton_forward.s5 by
  rw [iterate_guard (fun q => ∀ i j : Fin N, i < j → unflatten_pos q.1 i ≠ unflatten_pos q.1 j)
    _ _ _ Prod.fst]

plato_view newton_forward.s7 := newton_forward.s6 as
  fun N _ _ _ _ _ _ _ _ (r : Bool × (ℝ^(N * 3)) × (ℝ^(N * 3))) => if r.1 then r.2.1 else _

plato_stage newton_forward.s8 := newton_forward.s7 by
  unfold flatten_pos
  rw [flatten_pt3 (fun k => (pos.get k).toReal), flatten_pt3 (fun k => (vel.get k).toReal),
    flat_euler (fun q => ∀ i j : Fin N, i < j → unflatten_pos q.1 i ≠ unflatten_pos q.1 j)]

plato_view newton_forward.s9 := newton_forward.s8 as fun N _ _ _ _ _ _ _ _ r =>
  Prod.map id (Prod.map (vecOf (N * 3)) (vecOf (N * 3))) r

plato_stage newton_forward.s10 := newton_forward.s9 by
  simp (config := { zeta := false }) only [neg_gradient_lj_U, unflatten_vecOf]

#print newton_forward.s10
