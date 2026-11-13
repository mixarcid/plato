import Mathlib

/-!
Exact rewrites of real-number expressions. They hold over ℝ but not over floats, so they run
before the float conversion. See "Real-number algebra" in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

/-- `even_pow_of_norm`: `(a / ‖v‖)^n` becomes `(a^2 / ‖v‖^2)^(n / 2)` for even `n`, which removes
the square root inside the norm. Exact, given `n` is even; no condition on `v`. -/
theorem even_pow_of_norm {E : Type*} [SeminormedAddCommGroup E] (a : ℝ) (v : E) {n : ℕ} (hn : Even n) :
    (a / ‖v‖) ^ n = (a ^ 2 / ‖v‖ ^ 2) ^ (n / 2) := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, Nat.mul_div_cancel_left _ two_pos, pow_mul, div_pow]

/-- `norm_sq_expand`: the squared norm of a vector in ℝ^3 becomes the sum of its squared
components. Exact. -/
theorem norm_sq_expand (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `pow_to_mul`, square: `x^2` becomes `x * x`. Exact. -/
theorem pow_two_to_mul (x : ℝ) : x ^ 2 = x * x := sq x

/-- `pow_to_mul`, cube: `x^3` becomes `x * x * x`. Exact. -/
theorem pow_three_to_mul (x : ℝ) : x ^ 3 = x * x * x := by ring

/-- `pow_to_mul`, even power: `x^(2k)` becomes `(x^k)^2`, so `x^k` is computed once. Exact. -/
theorem pow_even_to_sq (x : ℝ) (k : ℕ) : x ^ (2 * k) = (x ^ k) ^ 2 := by ring

/-- `pow_to_mul`, odd power: `x^(k+1)` becomes `x^k * x`. Exact. -/
theorem pow_succ_to_mul (x : ℝ) (k : ℕ) : x ^ (k + 1) = x ^ k * x := pow_succ x k

open Lean Meta Simp in
/-- `pow_to_mul`: rewrites a real power `x ^ n` with a literal `n ≥ 2` into multiplications, one
lemma at a time: `x^2` and `x^3` directly, an even `n` as a square of `x^(n/2)`, an odd `n` as
`x^(n-1) * x`. Run with `simp only [powToMul]`, then `let_intro` shares the repeated factors. Exact. -/
simproc_decl powToMul ((_ : ℝ) ^ (_ : ℕ)) := fun e => do
  let_expr HPow.hPow _ _ _ _ x n := e | return .continue
  let some k := n.nat? | return .continue
  let step (thm : Name) (args : Array Expr) : SimpM Step := do
    let pf ← mkAppM thm args
    let some (_, _, rhs) := (← inferType pf).eq? | return .continue
    return .visit { expr := rhs, proof? := pf }
  if k == 2 then step ``pow_two_to_mul #[x]
  else if k == 3 then step ``pow_three_to_mul #[x]
  else if k ≥ 4 && k % 2 == 0 then step ``pow_even_to_sq #[x, mkNatLit (k / 2)]
  else if k ≥ 5 then step ``pow_succ_to_mul #[x, mkNatLit (k - 1)]
  else return .continue

end Plato
