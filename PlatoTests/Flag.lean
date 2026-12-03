import Plato

/-! Tests for `plato_flag` and the guard loop lemmas. -/

open Plato

plato_start flagTest.s0 := fun (n x : ℕ) => (fun r : Bool × ℕ => if r.1 then r.2 else 0)
  (Loop.range 0 n (true, x) fun _ q => if decide (q.2 < 100) = true then (q.1, q.2 + 1)
    else (false, q.2))

plato_view flagTest.s1 := flagTest.s0 as fun _ _ (r : Bool × ℕ) => if r.1 then r.2 else 0

plato_flag flagTest.s2 := flagTest.s1

/-- The loop keeps stepping and `and`s the test into the flag. -/
example : flagTest.s2 = fun n x =>
    Loop.range 0 n (true, x) fun _ q => (q.1 && decide (q.2 < 100), q.2 + 1) := rfl

/-- The certificate ends at the start, through the view. -/
example : flagTest.s0 = flagTest.s2.view flagTest.s2 :=
  Cert.eq_of_uses_nil flagTest.s2.cert rfl

/-- A test over the pairs is a nested Boolean loop. -/
example (p : ℕ → ℕ → Bool) (N : ℕ) :
    (∀ i j : Fin N, i < j → p ↑i ↑j = true) ↔
      Loop.range 0 N true (fun i b => Loop.range (i + 1) N b fun j b => b && p i j) = true := by
  simp only [forallPairsToLoop]
