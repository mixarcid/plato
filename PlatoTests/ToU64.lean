import Plato

/-! Tests for `nat_to_u64`: a loop with reads becomes a `UInt64` loop, given a precondition. -/

open Plato

plato_start dotUs0 := fun (N : ℕ) (_h : 16 * N < 2 ^ 64) (x y : F64Array N) =>
  Loop.range 0 N (F64.ofUInt64 0) fun i acc => acc + x.get i * y.get i
plato_stage dotUs1 := dotUs0 by fn_to_mem
plato_stage dotUs2 := dotUs1 by nat_to_u64

example : dotUs2 = fun N _ x y =>
    let mem := Mem.pack [x.1, y.1]
    let n := N.toUInt64
    Loop.rangeU64 0 n (F64.ofUInt64 0) fun i acc =>
      acc + mem.loadF64 (8 * i) * mem.loadF64 (8 * n + 8 * i) := rfl
