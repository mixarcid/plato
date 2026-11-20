import Mathlib

/-!
`grad_symbolic`: the derivative of a closed-form function `ℝ → ℝ`, with its `HasDerivAt` proof,
built by structural recursion with one lemma per construct: constants, the variable, `+`, `-`,
negation, `*`, `/` and `^ n`. Each lemma is stated for lambdas, so the driver only chooses which
to apply. See `grad_symbolic` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato.Deriv

variable {f g : ℝ → ℝ} {f' g' x : ℝ}

/-- A constant has derivative 0. -/
theorem const (x c : ℝ) : HasDerivAt (fun _ : ℝ => c) 0 x := hasDerivAt_const x c

/-- The variable has derivative 1. -/
theorem var (x : ℝ) : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' x

/-- The derivative of a sum. -/
theorem add (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x := hf.fun_add hg

/-- The derivative of a difference. -/
theorem sub (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x := hf.fun_sub hg

/-- The derivative of a negation. -/
theorem neg (hf : HasDerivAt f f' x) : HasDerivAt (fun t => -f t) (-f') x := hf.fun_neg

/-- The derivative of a product. -/
theorem mul (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := hf.fun_mul hg

/-- The derivative of a constant times a function. -/
theorem const_mul (c : ℝ) (hg : HasDerivAt g g' x) : HasDerivAt (fun t => c * g t) (c * g') x :=
  hg.const_mul c

/-- The derivative of a function times a constant. -/
theorem mul_const (c : ℝ) (hf : HasDerivAt f f' x) : HasDerivAt (fun t => f t * c) (f' * c) x :=
  hf.mul_const c

/-- The derivative of a quotient, where the denominator is nonzero. -/
theorem div (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun t => f t / g t) ((f' * g x - f x * g') / g x ^ 2) x := hf.fun_div hg hx

/-- The derivative of a function divided by a constant. -/
theorem div_const (c : ℝ) (hf : HasDerivAt f f' x) : HasDerivAt (fun t => f t / c) (f' / c) x :=
  hf.div_const c

/-- The derivative of a natural power. -/
theorem pow (n : ℕ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t ^ n) (n * f x ^ (n - 1) * f') x := hf.fun_pow n

open Lean Meta Elab Tactic

/-- The derivative at `x` of `e`, a real expression in the variable `t`, with a proof of
`HasDerivAt (fun t => e) D x` and the side goals `d ≠ 0` for each nonconstant denominator. Fails on
a construct it does not know. -/
partial def derive (t x e : Expr) : MetaM (Expr × Expr × Array MVarId) := do
  let fn (a : Expr) : MetaM Expr := mkLambdaFVars #[t] a
  let at_ (a : Expr) : Expr := a.replaceFVar t x
  let isConst (a : Expr) : Bool := !a.containsFVar t.fvarId!
  if isConst e then return (← mkNumeral (mkConst ``Real) 0, mkApp2 (mkConst ``const) x e, #[])
  if e == t then return (← mkNumeral (mkConst ``Real) 1, mkApp (mkConst ``var) x, #[])
  let bin (lem : Name) (a b : Expr) (D : Expr → Expr → Expr → Expr → MetaM Expr) := do
    let (da, pa, ga) ← derive t x a
    let (db, pb, gb) ← derive t x b
    let p := mkAppN (mkConst lem) #[← fn a, ← fn b, da, db, x, pa, pb]
    return (← D da db (at_ a) (at_ b), p, ga ++ gb)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin ``add a b fun da db _ _ => mkAppM ``HAdd.hAdd #[da, db]
  | (``HSub.hSub, #[_, _, _, _, a, b]) => bin ``sub a b fun da db _ _ => mkAppM ``HSub.hSub #[da, db]
  | (``Neg.neg, #[_, _, a]) =>
    let (da, pa, ga) ← derive t x a
    return (← mkAppM ``Neg.neg #[da], mkAppN (mkConst ``neg) #[← fn a, da, x, pa], ga)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if isConst a then
      let (db, pb, gb) ← derive t x b
      return (← mkAppM ``HMul.hMul #[a, db], mkAppN (mkConst ``const_mul) #[← fn b, db, x, a, pb], gb)
    if isConst b then
      let (da, pa, ga) ← derive t x a
      return (← mkAppM ``HMul.hMul #[da, b], mkAppN (mkConst ``mul_const) #[← fn a, da, x, b, pa], ga)
    bin ``mul a b fun da db ax bx => do
      mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[da, bx], ← mkAppM ``HMul.hMul #[ax, db]]
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    if isConst b then
      let (da, pa, ga) ← derive t x a
      return (← mkAppM ``HDiv.hDiv #[da, b], mkAppN (mkConst ``div_const) #[← fn a, da, x, b, pa], ga)
    let (da, pa, ga) ← derive t x a
    let (db, pb, gb) ← derive t x b
    let (ax, bx) := (at_ a, at_ b)
    let hx ← mkFreshExprMVar (← mkAppM ``Ne #[bx, ← mkNumeral (mkConst ``Real) 0])
    let p := mkAppN (mkConst ``div) #[← fn a, ← fn b, da, db, x, pa, pb, hx]
    let num ← mkAppM ``HSub.hSub #[← mkAppM ``HMul.hMul #[da, bx], ← mkAppM ``HMul.hMul #[ax, db]]
    let D ← mkAppM ``HDiv.hDiv #[num, ← mkAppM ``HPow.hPow #[bx, ← mkNumeral (mkConst ``Nat) 2]]
    return (D, p, ga ++ gb |>.push hx.mvarId!)
  | (``HPow.hPow, #[_, nT, _, _, a, n]) =>
    unless nT.isConstOf ``Nat do throwError "grad_symbolic: not a natural power:{indentExpr e}"
    let (da, pa, ga) ← derive t x a
    let some k ← (evalNat n).run | throwError "grad_symbolic: not a numeral exponent:{indentExpr n}"
    let nR ← mkAppOptM ``Nat.cast #[mkConst ``Real, none, n]
    let D ← mkAppM ``HMul.hMul #[← mkAppM ``HMul.hMul #[nR, ← mkAppM ``HPow.hPow #[at_ a, (← mkNumeral (mkConst ``Nat) (k - 1))]], da]
    return (D, mkAppN (mkConst ``pow) #[← fn a, da, x, n, pa], ga)
  | _ => throwError "grad_symbolic: cannot differentiate{indentExpr e}"

/-- `grad_symbolic` closes a goal `HasDerivAt F D x` for a closed-form `F : ℝ → ℝ`: it builds a
derivative `D'` and its proof, and leaves the goal `D' = D` and a goal `d ≠ 0` for each
denominator. Exact. -/
elab "grad_symbolic" : tactic => liftMetaTactic fun g => do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
  unless ty.isAppOf ``HasDerivAt && ty.getAppNumArgs ≥ 3 do
    throwError "grad_symbolic: the goal is not HasDerivAt F D x:{indentExpr ty}"
  let args := ty.getAppArgs
  let (F, D, x) := (args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!)
  let F ← etaExpand F.headBeta
  let .lam n tyT body _ := F | throwError "grad_symbolic: not a function{indentExpr F}"
  withLocalDecl n .default tyT fun t => do
    let (D', p, sides) ← derive t x (body.instantiate1 t).headBeta
    let eq ← mkFreshExprMVar (← mkEq D' D)
    let pf ← mkAppM ``HasDerivAt.congr_deriv #[p, eq]
    g.assign pf
    return eq.mvarId! :: sides.toList

end Plato.Deriv
