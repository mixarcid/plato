import Plato

/-! Tests for `reuse_buffer`. -/

open Plato

plato_start reuseTest.s0 := fun (n : ℕ) (x : F64) =>
  Loop.range 0 n x fun _ q => let w := (PackedArray.zero F64 2).set 0 q; w.get 0 + q

plato_stage reuseTest.s1 := reuseTest.s0 by reuse_buffer

/-- The array joins the loop state, is cleared each step, and is kept for the next. -/
example : reuseTest.s1 = fun n x =>
    (Loop.range 0 n (x, PackedArray.zero F64 2) fun _ p =>
      let w := (Loop.range 0 2 p.2 fun k b => b.set k (F64.ofUInt64 0)).set 0 p.1
      (w.get 0 + p.1, w)).1 := rfl
