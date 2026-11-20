import Plato

/-! Tests for `fn_to_mem`: reads of two arrays inside a loop become reads of their buffers. -/

open Plato

plato_start dot.s0 := fun (N : ℕ) (x y : F64Array N) =>
  Loop.range 0 N (F64.ofUInt64 0) fun i acc => acc + x.get i * y.get i
plato_stage dot.s1 := dot.s0 by fn_to_mem

example : dot.s1 = fun N x y =>
    Loop.range 0 N (F64.ofUInt64 0) fun i acc =>
      acc + x.1.read F64 (8 * i) * y.1.read F64 (8 * i) := rfl
