import Plato
import «lj»
import «lj_F»

/-! The compilation of `newton_forward`, the trajectory, from the spec towards LLVM. See
`docs/PLAN.md`, rung 4a. -/

open Plato

/-- Flattening undoes unflattening. -/
theorem flatten_unflatten_pos {N : ℕ} (x : ℝ^(N * 3)) : flatten_pos (unflatten_pos x) = x :=
  flatten_unflatten x

/-- Minus the gradient of the flattened energy is the flattened force. -/
theorem neg_gradient_lj_U {N : ℕ} (σ ε : Fin N → Fin N → ℝ) (x : ℝ^(N * 3)) :
    -gradient (flatten_U (lj_U σ ε)) x = flatten_pos (lj_F σ ε (unflatten_pos x)) := by
  simp only [lj_F, flatten_unflatten_pos]

/-- Unflattening a flat state read as a vector gives its points. -/
theorem unflatten_vecOf {N : ℕ} (a : ℕ → ℝ) :
    unflatten_pos (vecOf (N * 3) a) = fun i : Fin N => pt3 (a (3 * i)) (a (3 * i + 1)) (a (3 * i + 2)) :=
  invFun_vecOf a

/-- The flat state of the points of an array of `3 * N` floats is the array's values. -/
theorem flatOf_flatten_unflatten3 {N : ℕ} (A : F64Array (3 * N)) (k : ℕ) :
    flatOf (flatten_pos (unflatten3 N A.toReals)) k = (A.get k).toReal := by
  unfold flatOf flatten_pos
  split_ifs with h
  · rw [PiLp.toLp_apply, unflatten3_apply, ← PackedArray.toReals_apply]
    have hd : ((⟨k, h⟩ : Fin (N * 3)).divNat : ℕ) = k / 3 := Fin.coe_divNat _
    have hm : ((⟨k, h⟩ : Fin (N * 3)).modNat : ℕ) = k % 3 := Fin.coe_modNat _
    generalize (⟨k, h⟩ : Fin (N * 3)).modNat = c at hm
    generalize (⟨k, h⟩ : Fin (N * 3)).divNat = i at hd
    fin_cases c <;> simp at hm <;> simp [hd] <;> congr 1 <;> omega
  · exact (PackedArray.toReals_of_ge A (by omega)).symm

plato_start newton_forward.s0 := fun N (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos vel : Positions N)
    (t : ℝ) => newton_forward (lj_U σ ε) pos vel t

plato_restrict newton_forward.s1 := newton_forward.s0 via fun (N : ℕ)
    (_h : 16 * (N * N) + 24 * N < 2 ^ 64) (σ ε : F64Array (N * N)) (pos vel : F64Array (3 * N))
    (n : ℕ) (_hn : n < 2 ^ 64) (dt : F64) (_hdt : 0 < dt.toReal) =>
  newton_forward.s0 N (fun i j => (σ.get (N * ↑i + ↑j)).toReal)
    (fun i j => (ε.get (N * ↑i + ↑j)).toReal)
    (fun i => pt3 (pos.get (3 * ↑i)).toReal (pos.get (3 * ↑i + 1)).toReal
      (pos.get (3 * ↑i + 2)).toReal)
    (fun i => pt3 (vel.get (3 * ↑i)).toReal (vel.get (3 * ↑i + 1)).toReal
      (vel.get (3 * ↑i + 2)).toReal)
    (n * dt.toReal)

plato_stage newton_forward.s2 := newton_forward.s1 by
  unfold newton_forward newton_forward_flat NewtonForward; simp only [slope_limit]



plato_limit newton_forward.s3 := newton_forward.s2 at dt.toReal, _hdt by backward, forward

plato_stage newton_forward.s4 := newton_forward.s3 by
  rw [grid_solution_fst (fun x u => -gradient (flatten_U (lj_U
    (fun i j => (σ.get (N * ↑i + ↑j)).toReal) (fun i j => (ε.get (N * ↑i + ↑j)).toReal))) x - u)
    _ _ _hdt]

plato_view newton_forward.s5 := newton_forward.s4 as fun N _ _ _ _ _ _ _ _ _ x => unflatten_pos x

plato_stage newton_forward.s6 := newton_forward.s5 by
  rw [iterate_guard (fun q => ∀ i j : Fin N, i < j → sqDistRnd (unflatten_pos q.1 i) (unflatten_pos q.1 j) ≠ 0)
    _ _ _ Prod.fst]

plato_view newton_forward.s7 := newton_forward.s6 as
  fun N _ _ _ _ _ _ _ _ _ (r : Bool × (ℝ^(N * 3)) × (ℝ^(N * 3))) => if r.1 then r.2.1 else _

plato_stage newton_forward.s8 := newton_forward.s7 by
  unfold flatten_pos
  rw [flatten_pt3 (fun k => (pos.get k).toReal), flatten_pt3 (fun k => (vel.get k).toReal),
    flat_euler (fun q => ∀ i j : Fin N, i < j → sqDistRnd (unflatten_pos q.1 i) (unflatten_pos q.1 j) ≠ 0)]

plato_view newton_forward.s9 := newton_forward.s8 as fun N _ _ _ _ _ _ _ _ _ r =>
  Prod.map id (Prod.map (vecOf (N * 3)) (vecOf (N * 3))) r

plato_stage newton_forward.s10 := newton_forward.s9 by
  simp (config := { zeta := false }) only [neg_gradient_lj_U, unflatten_vecOf]

plato_approx newton_forward.s11 := newton_forward.s10 by round64

plato_fold newton_forward.s12 := newton_forward.s11 size 3 * N

plato_stage newton_forward.s13 := newton_forward.s12 by
  simp (config := { zeta := false }) only [PackedArray.toReals_apply, sqDistRnd_pt3, ← dite_eq_ite]

plato_use newton_forward.s14 := newton_forward.s13 using lj_F.s17 by
  intro i j hij; exact ne_of_sqdist_ne_zero (by solve_by_elim)

plato_stage newton_forward.s15 := newton_forward.s14 by
  inline_let f
  simp (config := { zeta := false }) only [flatOf_flatten_unflatten3,
    Flt.add_mul_ofReal_sub (e := 11) (m := 52) (by norm_num)]

plato_stage newton_forward.s16 := newton_forward.s15 by
  simp (config := { zeta := false }) only [lj_F.s17]
  simp (config := { zeta := false }) only [dite_eq_ite]
  simp (config := { zeta := false }) only [Flt.toReal_add_ne_zero_iff (e := 11) (m := 52)
    (by norm_num), forallPairsToLoop]

plato_flag newton_forward.s17 := newton_forward.s16

plato_stage newton_forward.s18 := newton_forward.s17 by
  float_lets
  loop_fuse
  float_lets
  loop_fuse
  float_lets
  cse_lets

plato_stage newton_forward.s19 := newton_forward.s18 by reuse_buffer

plato_stage newton_forward.s20 := newton_forward.s19 by fn_to_mem

plato_stage newton_forward.s21 := newton_forward.s20 by nat_to_u64

plato_stage newton_forward.s22 := newton_forward.s21 by
  float_lets
  bind_loops

plato_lower newton_forward.s23 := newton_forward.s22 as "newton_forward"

/-- The compiled trajectory: `newton_forward.s0`'s certificate down to the native code. -/
plato_native newton_forward_compiled := newton_forward.s23

#print newton_forward.s23
#plato_report newton_forward_compiled

/-- Two atoms, one step of `dt = 0.5` from rest: whether they stayed apart, then the positions and
velocities. The velocities are half the forces of `lj_F.test`, and the positions move by half the
velocities. -/
def newton_forward.test : Option (Bool × List Float × List Float) := do
  let σ ← PackedArray.ofBytes? (2 * 2) (lj_F.bytesOf [1, 1, 1, 1])
  let ε ← PackedArray.ofBytes? (2 * 2) (lj_F.bytesOf [1, 1, 1, 1])
  let pos ← PackedArray.ofBytes? (3 * 2) (lj_F.bytesOf [0, 0, 0, 1.1, 0.2, -0.3])
  let vel ← PackedArray.ofBytes? (3 * 2) (lj_F.bytesOf [0, 0, 0, 0, 0, 0])
  let dt : F64 := F64.ofUInt64 (0.5 : Float).toBits
  if hdt : 0 < dt.toReal then
    let (ok, x, u) := newton_forward_compiled 2 (by norm_num) σ ε pos vel 1 (by norm_num) dt hdt
    let vals (a : F64Array (3 * 2)) := (List.range 6).map fun k => Float.ofBits (a.get k).toUInt64
    return (ok, vals x, vals u)
  else none

/-- info: some (true,
 [0.345500, 0.062818, -0.094227, 0.754500, 0.137182, -0.205773],
 [0.690999, 0.125636, -0.188454, -0.690999, -0.125636, 0.188454]) -/
#guard_msgs in
#eval newton_forward.test
