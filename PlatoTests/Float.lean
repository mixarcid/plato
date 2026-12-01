import Plato.Float

/-! Tests for the float model: values of concrete patterns, exact constants, and folding rounded operations. -/

/-- The pattern of the Float64 constant 4.0. -/
def four : F64 := F64.ofUInt64 0x4010000000000000

example : four.decode = some (false, 2 ^ 52, -50) := by decide

example : four.toReal = 4 := by
  rw [Flt.toReal_of_decode (show four.decode = some (false, 2 ^ 52, -50) by decide)]
  norm_num

/-- `const_exact` for 4: rounding the real 4 to Float64 gives 4. -/
example : Flt.rnd 11 52 4 = 4 := by
  have h : four.toReal = 4 := by
    rw [Flt.toReal_of_decode (show four.decode = some (false, 2 ^ 52, -50) by decide)]
    norm_num
  rw [← h, Flt.rnd_toReal four (by decide)]

/-- Folding: a rounded real sum of two floats is the float sum, read as a real. -/
example (a b : F64) : Flt.rnd 11 52 (a.toReal + b.toReal) = (a + b).toReal :=
  (Flt.toReal_add a b).symm

/-- Negation of the smallest subnormal flips only the sign bit. -/
example : (-(F64.ofUInt64 1)).toUInt64 = 0x8000000000000001 := by decide

/-- info: 4.000000 -/
#guard_msgs in
#eval F64.ofFloat 4.0

/-- The fused update holds for Float64 patterns. -/
example (u d a : F64) : u + d * Flt.ofReal (a.toReal - u.toReal) = u + d * (a - u) :=
  Flt.add_mul_ofReal_sub (by norm_num) u d a

