import Plato.Session
import Plato.Algebra
import Plato.Float

/-! Tests for the compilation session: exact stages through `let`s, and a restriction to floats. -/

open Plato

/-- A small spec. -/
noncomputable def sq_plus (x y : ℝ) : ℝ := let s := x + y; s ^ 2 + s

plato_start sq_plus.s0 := sq_plus
plato_stage sq_plus.s1 := sq_plus.s0 by unfold sq_plus

/-- The `let` survives: the tactic runs on its value and on the body separately. -/
plato_stage sq_plus.s2 := sq_plus.s1 by simp only [powToMul]

example : sq_plus.s2 = fun x y => let s := x + y; s * s + s := rfl

plato_restrict sq_plus.s3 := sq_plus.s2 via fun (a b : F64) => sq_plus.s2 a.toReal b.toReal

example : sq_plus.s3.cert.uses = [] := by decide
example (a b : F64) : sq_plus a.toReal b.toReal = sq_plus.s3 a b :=
  congrFun (congrFun (Cert.eq_of_uses_nil sq_plus.s3.cert (by decide)) a) b
