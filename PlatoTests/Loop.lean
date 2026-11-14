import Plato.Loop

/-! Tests for the loop functions: evaluation, and the sum-to-loop lemmas on small instances. -/

open Plato Loop

example : range 2 5 0 (fun i acc => acc + i) = 9 := by decide
example : range 5 2 7 (fun i acc => acc + i) = 7 := by decide
example : rangeU64 1 4 (0 : ℕ) (fun i acc => acc + i.toNat) = 6 := by decide

example (f : ℕ → ℝ) : ∑ i : Fin 3, f ↑i = range 0 3 0 (fun i acc => acc + f i) := sum_to_loop 3 f

example (a : ℝ) (f : ℕ → ℝ) :
    a + range 1 4 0 (fun j acc => acc + f j) = range 1 4 a (fun j acc => acc + f j) :=
  accumulator_thread a 1 4 f
