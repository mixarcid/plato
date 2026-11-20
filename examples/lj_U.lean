import Plato
import «lj»

open Plato

plato_start lj_U.s0 := fun N => @lj_U N

plato_stage lj_U.s1 := lj_U.s0 by unfold lj_U lj_pair_U; zeta

plato_stage lj_U.s2 := lj_U.s1 by
  simp only [even_pow_of_norm _ _ (by decide : Even 12), even_pow_of_norm _ _ (by decide : Even 6),
    Nat.reduceDiv]

plato_stage lj_U.s3 := lj_U.s2 by simp only [norm_sq_expand, PiLp.sub_apply]

plato_stage lj_U.s4 := lj_U.s3 by simp only [powToMul]

plato_restrict lj_U.s5 := lj_U.s4 via fun (N : ℕ) (_h : 16 * (N * N) + 24 * N < 2 ^ 64)
    (σ ε : F64Array (N * N)) (pos : F64Array (3 * N)) =>
  lj_U.s4 N (fun i j => (σ.get (N * ↑i + ↑j)).toReal) (fun i j => (ε.get (N * ↑i + ↑j)).toReal)
    (fun i => !₂[(pos.get (3 * ↑i)).toReal, (pos.get (3 * ↑i + 1)).toReal,
      (pos.get (3 * ↑i + 2)).toReal])

plato_stage lj_U.s6 := lj_U.s5 by
  simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

plato_stage lj_U.s7 := lj_U.s6 by simp only [sumToLoop]

plato_stage lj_U.s8 := lj_U.s7 by simp only [Loop.accumulator_thread]

plato_stage lj_U.s9 := lj_U.s8 by enter [4, i, acc, 4, j, acc]; let_intro

plato_stage lj_U.s10 := lj_U.s9 by hoist_invariant

plato_approx lj_U.s11 := lj_U.s10 by round64

plato_fold lj_U.s12 := lj_U.s11

plato_stage lj_U.s13 := lj_U.s12 by fn_to_mem
plato_stage lj_U.s14 := lj_U.s13 by nat_to_u64

/-- `lower_to_llvm`: two nested loops of LLVM blocks; the stage calls them through the LLVM
semantics on the arrays' buffers. -/
plato_lower lj_U.s15 := lj_U.s14 as "lj_U"

/-- `lj_U`, compiled: equal to `lj_U.s15`, and runs JIT-compiled native code. -/
plato_native lj_U_compiled := lj_U.s15

/-- The little-endian bytes of Float64 values, for the test below. -/
def lj_U.bytesOf (xs : List Float) : ByteArray :=
  xs.foldl (init := .empty) fun b x =>
    (List.range 8).foldl (init := b) fun b k => b.push (x.toBits >>> (8 * k).toUInt64).toUInt8

/-- Two atoms with `σ = ε = 1`: the energy of their one pair, as for `lj_pair_U`. -/
def lj_U.test : Option F64 := do
  let σ ← PackedArray.ofBytes? (2 * 2) (lj_U.bytesOf [1, 1, 1, 1])
  let ε ← PackedArray.ofBytes? (2 * 2) (lj_U.bytesOf [1, 1, 1, 1])
  let pos ← PackedArray.ofBytes? (3 * 2) (lj_U.bytesOf [0, 0, 0, 1.1, 0.2, -0.3])
  return lj_U_compiled 2 (by norm_num) σ ε pos

/-- info: some (-0.971513) -/
#guard_msgs in
#eval lj_U.test
