import Plato.Deriv

/-! Tests for `grad_symbolic`. -/

/-- A polynomial. -/
example (x : ℝ) : HasDerivAt (fun t : ℝ => 3 * t ^ 2 + t) (6 * x + 1) x := by
  grad_symbolic; push_cast; ring

/-- The pair energy as a function of the squared distance, away from 0. -/
example (s e x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => 4 * e * ((s ^ 2 / t) ^ 6 - (s ^ 2 / t) ^ 3))
      (-(24 * e * (2 * (s ^ 2 / x) ^ 6 - (s ^ 2 / x) ^ 3) / x) / 2) x := by
  grad_symbolic
  · field_simp; ring
  · exact hx
  · exact hx
