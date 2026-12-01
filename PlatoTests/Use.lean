import Plato

/-! Tests for `plato_use` and `inline_let`. -/

open Plato

plato_start useTest.inner.s0 := fun (x : ℝ) => x * 2

plato_stage useTest.inner.s1 := useTest.inner.s0 by rw [mul_two]

plato_start useTest.outer.s0 := fun (x : ℝ) => (let y := x * 2 + 1; y * y) + 1

plato_use useTest.outer.s1 := useTest.outer.s0 using useTest.inner.s1

/-- The call `x * 2` is bound to `r` and computed by the inner chain's last stage. -/
example : useTest.outer.s1 = fun x => (let r := x + x; let y := r + 1; y * y) + 1 := rfl

plato_stage useTest.outer.s2 := useTest.outer.s1 by inline_let y

example : useTest.outer.s2 = fun x => (let r := x + x; (r + 1) * (r + 1)) + 1 := rfl
