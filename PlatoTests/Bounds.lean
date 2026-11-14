import Plato.Bounds

/-! Tests for `discharge_bounds`: index and buffer bounds from loop-index hypotheses. -/

open Plato

example (N i j : ℕ) (h1 : i < N) (h2 : j < N) : N * i + j < N * N := by discharge_bounds

example (N i j : ℕ) (σ ε : F64Array (N * N)) (h1 : i < N) (h2 : j < N) :
    8 * (N * N) + 8 * (N * i + j) + 8 ≤ (σ.1 ++ ε.1).size := by discharge_bounds

example (N i : ℕ) (h1 : i < N) : let t := 3 * i; t + 2 < 3 * N := by intro t; discharge_bounds
