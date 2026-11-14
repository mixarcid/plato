import Plato

/-! Tests for `fn_to_mem`: reads of two arrays inside a loop move into one packed buffer. -/

open Plato

plato_start dot.s0 := fun (N : ℕ) (x y : F64Array N) =>
  Loop.range 0 N (F64.ofUInt64 0) fun i acc => acc + x.get i * y.get i
plato_stage dot.s1 := dot.s0 by fn_to_mem

example : dot.s1 = fun N x y =>
    let mem := Mem.pack [x.1, y.1]
    Loop.range 0 N (F64.ofUInt64 0) fun i acc =>
      acc + mem.readF64 (8 * i) * mem.readF64 (8 * N + 8 * i) := rfl
