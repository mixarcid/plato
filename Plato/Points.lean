import Plato.Float

/-!
Points in 3D space stored flat: `unflatten3`, which reads a function `ℕ → ℝ` as `N` points in the
layout of `F64Array (3 * N)`, and `single_unflatten3`, which writes an update of one point as
three updates of the flat function. Also the componentwise form of distinct points, and decidable
equality of the real values of two floats. See "Array results" in `docs/SPEC.md`.
-/

namespace Plato

/-- The point with coordinates `x`, `y`, `z`. -/
abbrev pt3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]

/-- A flat function read as `N` points: point `i` is `F (3i), F (3i+1), F (3i+2)`. Additive. -/
def unflatten3 (N : ℕ) : (ℕ → ℝ) →+ (Fin N → EuclideanSpace ℝ (Fin 3)) where
  toFun F i := pt3 (F (3 * i)) (F (3 * i + 1)) (F (3 * i + 2))
  map_zero' := by ext i c; fin_cases c <;> rfl
  map_add' F G := by ext i c; fin_cases c <;> rfl

theorem unflatten3_apply (N : ℕ) (F : ℕ → ℝ) (i : Fin N) :
    unflatten3 N F i = pt3 (F (3 * i)) (F (3 * i + 1)) (F (3 * i + 2)) := rfl

/-- `single_unflatten3`: updating point `i` by `v` is updating the flat function at `3i`, `3i+1`
and `3i+2` by `v`'s coordinates. Exact. -/
theorem single_unflatten3 {N : ℕ} (i : Fin N) (v : EuclideanSpace ℝ (Fin 3)) :
    Pi.single i v = unflatten3 N ((Pi.single (3 * (i : ℕ)) (v 0) : ℕ → ℝ) +
      Pi.single (3 * (i : ℕ) + 1) (v 1) + Pi.single (3 * (i : ℕ) + 2) (v 2)) := by
  ext i' c
  simp only [unflatten3_apply, Pi.add_apply, Pi.single_apply]
  by_cases h : i' = i
  · subst h; fin_cases c <;> simp
  · have hi : (i' : ℕ) ≠ i := fun e => h (Fin.ext e)
    fin_cases c <;> simp [h] <;> (repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]) <;> simp

/-- Two points differ if their coordinates are not all equal. -/
theorem pt3_ne {x y z x' y' z' : ℝ} (h : ¬ (x = x' ∧ y = y' ∧ z = z')) :
    pt3 x y z ≠ pt3 x' y' z' := by
  intro e
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1, p 2)) e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at this
  exact h this

/-- Two points differ exactly when their coordinates are not all equal. -/
theorem pt3_ne_iff {x y z x' y' z' : ℝ} :
    pt3 x y z ≠ pt3 x' y' z' ↔ ¬ (x = x' ∧ y = y' ∧ z = z') := by
  refine ⟨fun h e => h (by rw [e.1, e.2.1, e.2.2]), pt3_ne⟩

/-- The squared distance of two points, each operation rounded to Float64, in the order
`(dx * dx + dy * dy) + dz * dz` with `dx = a 0 - b 0`. A cheap distinctness test: see
`ne_of_sqdist_ne_zero`. -/
noncomputable def sqDistRnd (a b : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let r := Flt.rnd 11 52
  let dx := r (a 0 - b 0)
  let dy := r (a 1 - b 1)
  let dz := r (a 2 - b 2)
  r (r (r (dx * dx) + r (dy * dy)) + r (dz * dz))

/-- `sqDistRnd` of points with float coordinates is the float computation. Exact. -/
theorem sqDistRnd_pt3 (a b c a' b' c' : F64) :
    sqDistRnd (pt3 a.toReal b.toReal c.toReal) (pt3 a'.toReal b'.toReal c'.toReal) =
      (((a - a') * (a - a') + (b - b') * (b - b')) + (c - c') * (c - c')).toReal := by
  simp [sqDistRnd, Flt.toReal_add, Flt.toReal_sub, Flt.toReal_mul]

/-- Three float coordinates whose rounded squared distance, `(dx * dx + dy * dy) + dz * dz` with
`dx = a - a'`, is nonzero are not all equal as reals. -/
theorem ne_of_sqdist_ne_zero {a b c a' b' c' : F64}
    (h : (((a - a') * (a - a') + (b - b') * (b - b')) + (c - c') * (c - c')).toReal ≠ 0) :
    ¬ (a.toReal = a'.toReal ∧ b.toReal = b'.toReal ∧ c.toReal = c'.toReal) := by
  rintro ⟨h1, h2, h3⟩
  apply h
  simp only [Flt.toReal_add, Flt.toReal_sub, Flt.toReal_mul, h1, h2, h3, sub_self,
    Flt.rnd_zero (by norm_num : 0 < 11), mul_zero, add_zero]

section Updates

variable {α M : Type*} [AddCommGroup M]

/-- Additions of functions reassociated to the left, so updates apply one at a time. -/
theorem fn_add_add (f g h : α → M) : f + (g + h) = f + g + h := (add_assoc f g h).symm

/-- Subtractions of a sum of functions as successive subtractions. -/
theorem fn_sub_add (f g h : α → M) : f - (g + h) = f - g - h := sub_add_eq_sub_sub f g h

/-- An addition of a difference of functions as an addition then a subtraction. -/
theorem fn_add_sub (f g h : α → M) : f + (g - h) = f + g - h := (add_sub_assoc f g h).symm

/-- `add_single`: adding `x` at `k` updates the entry at `k`. Exact. -/
theorem add_single [DecidableEq α] (f : α → M) (k : α) (x : M) :
    f + Pi.single k x = Function.update f k (f k + x) := by
  ext j; by_cases h : j = k <;> simp [h]

/-- `sub_single`: subtracting `x` at `k` updates the entry at `k`. Exact. -/
theorem sub_single [DecidableEq α] (f : α → M) (k : α) (x : M) :
    f - Pi.single k x = Function.update f k (f k - x) := by
  ext j; by_cases h : j = k <;> simp [h]

end Updates

open Lean Meta Elab Tactic Conv in
/-- Binds each state of a chain of `Function.update`s with a `let`: a chain
`update (update f k₁ v₁) k₂ v₂[update f k₁ v₁]` becomes `let s₁ := update f k₁ v₁; update s₁ k₂ v₂[s₁]`,
so no intermediate state is written twice. Definitionally equal by zeta reduction. -/
partial def shareUpdates (e : Expr) : MetaM Expr := do
  match e with
  | .lam n ty b bi =>
    withLocalDecl n bi ty fun x => do mkLambdaFVars #[x] (← shareUpdates (b.instantiate1 x))
  | .letE n ty v b _ =>
    let v ← shareUpdates v
    withLetDecl n ty v fun x => do mkLetFVars #[x] (← shareUpdates (b.instantiate1 x))
  | .mdata _ b => shareUpdates b
  | .app .. =>
    if e.isAppOfArity ``Function.update 6 then
      -- The chain from the top: the updates `U_n, …, U_1` above a base that is not an update.
      let mut chain := #[]
      let mut cur := e
      while cur.isAppOfArity ``Function.update 6 do
        chain := chain.push cur
        cur := cur.getArg! 3
      let base ← shareUpdates cur
      let rec build (i : Nat) (prev prevShared : Expr) (vars : Array Expr) : MetaM Expr := do
        -- `i` counts down through `chain`; `prev` is the original state below `chain[i]`.
        let u := chain[i]!
        let args := u.getAppArgs
        let v := args[5]!.replace fun t => if t == prev then some prevShared else none
        let k := args[4]!.replace fun t => if t == prev then some prevShared else none
        let val := mkAppN u.getAppFn (args.set! 3 prevShared |>.set! 4 k |>.set! 5 v)
        if i == 0 then mkLetFVars vars val
        else withLetDecl (.mkSimple s!"s{vars.size}") (← inferType u) val fun s =>
          build (i - 1) u s (vars.push s)
      build (chain.size - 1) cur base #[]
    else
      return mkAppN (← shareUpdates e.getAppFn) (← e.getAppArgs.mapM shareUpdates)
  | _ => return e

open Lean Meta Elab Tactic Conv in
/-- `add_single`: a sum of `Pi.single` updates added to or subtracted from a function becomes a
chain of `Function.update`s, applied one at a time from the left, each state bound by a `let`.
Exact; reassociating additions of functions only, so the order of the real operations inside the
updates is unchanged. -/
elab "add_single" : conv => do
  -- Reassociate first, since `simp` rewrites inner terms first.
  evalTactic (← `(conv| simp (config := { zeta := false }) only [fn_add_add, fn_sub_add, fn_add_sub]))
  evalTactic (← `(conv| simp (config := { zeta := false }) only [add_single, sub_single]))
  changeLhs (← shareUpdates (← instantiateMVars (← getLhs)))

end Plato

namespace Flt

variable {e m : ℕ}

/-- The value of a pattern as a rational; infinities and NaN read as 0. Computable. -/
def toRat (x : Flt e m) : ℚ :=
  match x.decode with
  | none => 0
  | some (s, M, E) => (if s then -1 else 1) * M * (2 : ℚ) ^ E

theorem toReal_eq_toRat (x : Flt e m) : x.toReal = (x.toRat : ℝ) := by
  unfold toReal toRat
  cases x.decode with
  | none => simp
  | some v => obtain ⟨s, M, E⟩ := v; cases s <;> simp

/-- Whether two floats have the same real value is decided through their rational values. -/
instance (x y : Flt e m) : Decidable (x.toReal = y.toReal) :=
  decidable_of_iff (x.toRat = y.toRat) (by rw [toReal_eq_toRat, toReal_eq_toRat]; exact_mod_cast Iff.rfl)

end Flt
