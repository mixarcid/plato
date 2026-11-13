import Plato.Algebra
import Plato.Structure
import «lj»

/-! Tests for the real-number rewrites and `let_intro`: `lj_pair_U` taken to the form of stage 4 of the trace. -/

open Plato

example (σ ε : ℝ) (p1 p2 : ℝ^3) : lj_pair_U σ ε p1 p2 =
    let dx := p1 0 - p2 0
    let dz := p1 2 - p2 2
    let dy := p1 1 - p2 1
    let s2 := σ * σ / (dx * dx + dy * dy + dz * dz)
    let s6 := s2 * s2 * s2
    4 * ε * (s6 * s6 - s6) := by
  conv_lhs =>
    unfold lj_pair_U
    simp only [even_pow_of_norm _ _ (by decide : Even 12), even_pow_of_norm _ _ (by decide : Even 6),
      Nat.reduceDiv]
    simp only [norm_sq_expand, PiLp.sub_apply, powToMul]
    let_intro

/-- `pow_to_mul` shares the cube in a sixth power. -/
example (x : ℝ) : x ^ 6 = (x * x * x) * (x * x * x) := by
  conv_lhs => simp only [powToMul]

/-- `rewrite_by` is Mathlib's conv tactic `equals`: replace a term by a given equal one, proven by a tactic. -/
example (a b : ℝ) : (a + b) ^ 2 = a * a + 2 * a * b + b * b := by
  conv_lhs => equals a * a + 2 * a * b + b * b => ring
