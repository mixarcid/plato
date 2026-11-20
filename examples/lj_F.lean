import Plato
import «lj»

/-! The compilation of `lj_F`, the forces, from the spec towards LLVM. See `docs/PLAN.md`, rung 3. -/

open Plato

plato_start lj_F.s0 := fun N => @lj_F N

plato_stage lj_F.s1 := lj_F.s0 by
  unfold lj_F flatten_U unflatten_pos flatten_pos lj_U lj_pair_U; zeta

plato_stage lj_F.s2 := lj_F.s1 by
  simp only [even_pow_of_norm _ _ (by decide : Even 12), even_pow_of_norm _ _ (by decide : Even 6),
    Nat.reduceDiv]

plato_restrict lj_F.s3 := lj_F.s2 via fun (N : ℕ) (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N)
    (_hd : ∀ i j : Fin N, i < j → pos i ≠ pos j) => lj_F.s2 N σ ε pos


plato_stage lj_F.s4 := lj_F.s3 by
  pair_force _hd using fun i j t => 24 * ε i j * (2 * (σ i j ^ 2 / t) ^ 6 - (σ i j ^ 2 / t) ^ 3) / t

plato_stage lj_F.s5 := lj_F.s4 by simp only [unflatten_flatten]

plato_restrict lj_F.s6 := lj_F.s5 via fun (N : ℕ) (_h : 16 * (N * N) + 24 * N < 2 ^ 64)
    (σ ε : F64Array (N * N)) (pos : F64Array (3 * N))
    (hd : ∀ i j : Fin N, i < j → ¬ ((pos.get (3 * ↑i)).toReal = (pos.get (3 * ↑j)).toReal ∧
      (pos.get (3 * ↑i + 1)).toReal = (pos.get (3 * ↑j + 1)).toReal ∧
      (pos.get (3 * ↑i + 2)).toReal = (pos.get (3 * ↑j + 2)).toReal)) =>
  lj_F.s5 N (fun i j => (σ.get (N * ↑i + ↑j)).toReal) (fun i j => (ε.get (N * ↑i + ↑j)).toReal)
    (fun i => pt3 (pos.get (3 * ↑i)).toReal (pos.get (3 * ↑i + 1)).toReal
      (pos.get (3 * ↑i + 2)).toReal)
    (by intro i j hij; exact pt3_ne (hd i j hij))

plato_stage lj_F.s7 := lj_F.s6 by
  simp only [single_unflatten3, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt3,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ← map_sub, ← map_sum, norm_sq_expand]

plato_stage lj_F.s8 := lj_F.s7 by simp only [powToMul]

plato_view lj_F.s9 := lj_F.s8 as fun N _ _ _ _ _ F => unflatten3 N F

plato_stage lj_F.s10 := lj_F.s9 by simp only [sumToLoop]

plato_stage lj_F.s11 := lj_F.s10 by simp only [Loop.accumulator_thread]

plato_stage lj_F.s12 := lj_F.s11 by enter [4, i, acc, 4, j, acc]; let_intro

plato_stage lj_F.s13 := lj_F.s12 by hoist_invariant

plato_stage lj_F.s14 := lj_F.s13 by add_single

plato_approx lj_F.s15 := lj_F.s14 by round64

plato_fold lj_F.s16 := lj_F.s15 size 3 * N

plato_stage lj_F.s17 := lj_F.s16 by promote_slots

plato_stage lj_F.s18 := lj_F.s17 by fn_to_mem

plato_stage lj_F.s19 := lj_F.s18 by nat_to_u64

plato_lower lj_F.s20 := lj_F.s19 as "lj_F"

/-- `lj_F`, compiled: equal to `lj_F.s20`, and runs JIT-compiled native code. -/
plato_native lj_F_compiled := lj_F.s20

#print axioms lj_F_compiled.cert

/-- The little-endian bytes of Float64 values, for the test below. -/
def lj_F.bytesOf (xs : List Float) : ByteArray :=
  xs.foldl (init := .empty) fun b x =>
    (List.range 8).foldl (init := b) fun b k => b.push (x.toBits >>> (8 * k).toUInt64).toUInt8

/-- Two atoms with `σ = ε = 1`: the forces on them, `x y z` per atom. -/
def lj_F.test : Option (List Float) := do
  let σ ← PackedArray.ofBytes? (2 * 2) (lj_F.bytesOf [1, 1, 1, 1])
  let ε ← PackedArray.ofBytes? (2 * 2) (lj_F.bytesOf [1, 1, 1, 1])
  let pos ← PackedArray.ofBytes? (3 * 2) (lj_F.bytesOf [0, 0, 0, 1.1, 0.2, -0.3])
  if hd : _ then
    let out := lj_F_compiled 2 (by norm_num) σ ε pos hd
    return (List.range 6).map fun k => Float.ofBits (out.get k).toUInt64
  else none

/-- info: some [1.381999, 0.251272, -0.376909, -1.381999, -0.251272, 0.376909] -/
#guard_msgs in
#eval lj_F.test
