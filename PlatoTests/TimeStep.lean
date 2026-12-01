import Plato.TimeStep

/-! Tests for time stepping: the grid of an exact solution, the guard loop, and `Limit` used once. -/

open Plato

/-- `s t = 2 t` steps by `+ 2` every unit of time; read at `n * 1` it is `2 * n` additions. -/
example (n : ℕ) : (fun t : ℝ => 2 * t) (n * 1) = (· + 2)^[n] 0 :=
  grid_of_step (by simp) (fun t _ => by ring) zero_le_one n

/-- A step function that is iterated is a loop. -/
example : (· + 3)^[4] 1 = Loop.range 0 4 1 (fun _ (s : ℕ) => s + 3) := iterate_to_loop _ _ _

/-- With a condition that always holds, the guard loop keeps its flag. -/
example : (Loop.range 0 3 (true, 0) fun _ (q : Bool × ℕ) =>
    if q.2 < 10 then (q.1, q.2 + 1) else (false, q.2)).1 = true := by decide

/-- `Limit` permits replacing the limit operator by the value at `h = 1/2`. -/
example : Limit.rel @HasLim0 (fun _ E L => E (1 / 2) = L) :=
  ⟨rfl, 1 / 2, by norm_num, Or.inl rfl⟩

/-- A damped spring, `x'' = -x - x'`, discretized with `dt = 1/10`: its spec-only grid trajectory
is the iterated symplectic Euler step. -/
example (n : ℕ) :
    ((Classical.epsilon (GridEqs (fun x u : ℝ => -x - u) 1 0 (1 / 10))).1 (n * (1 / 10)),
      (Classical.epsilon (GridEqs (fun x u : ℝ => -x - u) 1 0 (1 / 10))).2 (n * (1 / 10))) =
    (eulerStep (fun x u : ℝ => -x - u) (1 / 10))^[n] (1, 0) :=
  grid_solution _ _ _ (by norm_num) n
