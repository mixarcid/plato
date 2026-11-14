import Plato.Session

/-!
The approximation stage `plato_approx NAME := PREV by round64` (or `round32`): applies the rounding
rule once at every real arithmetic operation, from the leaves upward, recording one approximation
step per place. See `Round64` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Command

/-- Whether `e` is a real `+`, `-`, `*` or `/`. -/
def isRealOp (e : Expr) : MetaM Bool := do
  let .const n _ := e.getAppFn | return false
  unless [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].contains n && e.getAppNumArgs == 6 do
    return false
  return e.getArg! 0 == mkConst ``Real

/-- Whether `e` is `Flt.rnd e m r`. -/
def isRnd (e : Expr) : Bool := e.isAppOfArity ``Flt.rnd 3

/-- Rebuilds `e` with the first real operation that is not directly under `Flt.rnd`, in post-order,
replaced by `f s scope`. `scope` holds the variables bound around it, with let-bound variables
as plain variables. Returns `none` if there is no such operation. -/
partial def replaceFirstOp (f : Expr → Array Expr → MetaM Expr) (e : Expr)
    (scope : Array Expr := #[]) (underRnd := false) : MetaM (Option Expr) := do
  match e with
  | .lam n ty b bi =>
    withLocalDecl n bi ty fun x => do
      let some b' ← replaceFirstOp f (b.instantiate1 x) (scope.push x) | return none
      return some (.lam n ty (b'.abstract #[x]) bi)
  | .letE n ty v b nd =>
    if let some v' ← replaceFirstOp f v scope then return some (.letE n ty v' b nd)
    withLocalDecl n .default ty fun x => do
      let some b' ← replaceFirstOp f (b.instantiate1 x) (scope.push x) | return none
      return some (.letE n ty v (b'.abstract #[x]) nd)
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    for i in [:args.size] do
      let under := isRnd e && i == 2
      if let some a' ← replaceFirstOp f args[i]! scope under then
        return some (mkAppN fn (args.set! i a'))
    if !underRnd && (← isRealOp e) then return some (← f e scope)
    return none
  | .mdata _ b => replaceFirstOp f b scope underRnd
  | _ => return none

/-- The tuple type and value for a list of variables: `Unit` for none, the variable's own type for
one, and dependent pairs otherwise, since a variable's type may mention an earlier one (as
`F64Array (3 * N)` mentions `N`). -/
def tupleOf (vars : List Expr) : MetaM (Expr × Expr) := do
  match vars with
  | [] => return (mkConst ``Unit, mkConst ``Unit.unit)
  | [v] => return (← inferType v, v)
  | v :: rest =>
    let (ty, val) ← tupleOf rest
    let fam ← mkLambdaFVars #[v] ty
    let sigma ← mkAppM ``Sigma #[fam]
    return (sigma, ← mkAppOptM ``Sigma.mk #[none, fam, v, val])

/-- The components of `g`, a value of the tuple type for `n` variables. -/
def projections (g : Expr) : Nat → MetaM (List Expr)
  | 0 => return []
  | 1 => return [g]
  | n + 1 => do return (← mkAppM ``Sigma.fst #[g]) :: (← projections (← mkAppM ``Sigma.snd #[g]) n)

/-- The variables of `scope` that `s` uses, with the variables their types use, in scope order. -/
def usedVars (scope : Array Expr) (s : Expr) : MetaM (List Expr) := do
  let mut used := scope.filter fun v => s.containsFVar v.fvarId!
  let mut changed := true
  while changed do
    changed := false
    for v in scope do
      unless used.contains v do
        for u in used do
          if (← inferType u).containsFVar v.fvarId! then
            used := used.push v
            changed := true
            break
  return (scope.filter used.contains).toList

/-- One rounding step on `before`. Returns the term after it and the step as a `Cert` value
`Cert before after`, or `none` when every operation is already rounded. -/
def roundStep (rule : Name) (e m : Nat) (before : Expr) : MetaM (Option (Expr × Expr)) := do
  let rnd (r : Expr) := mkApp3 (mkConst ``Flt.rnd) (mkNatLit e) (mkNatLit m) r
  -- Pass 1: the place, its scope, and `lhs`, `rhs` as closed functions of the scope tuple.
  let found ← IO.mkRef (none : Option (Expr × Expr × Expr × String × Nat))
  let some _ ← replaceFirstOp (e := before) fun s scope => do
      let used ← usedVars scope s
      let (γ, _) ← tupleOf used
      let lhs ← withLocalDecl `g .default γ fun g => do
        mkLambdaFVars #[g] (s.replaceFVars used.toArray (← projections g used.length).toArray)
      let rhs ← withLocalDecl `g .default γ fun g => do
        mkLambdaFVars #[g] (rnd (lhs.beta #[g]))
      let place := " ".intercalate ((toString (← ppExpr s)).splitOn "\n" |>.map String.trimAscii |>.map toString)
      found.set (some (γ, lhs, rhs, place, used.length))
      return s
    | return none
  let some (γ, lhs, rhs, place, _) ← found.get | return none
  -- Pass 2: the context, with a hole `L` applied to the scope tuple.
  let ctx ← withLocalDecl `L .default (← mkArrow γ (mkConst ``Real)) fun L => do
    let some body ← replaceFirstOp (e := before) fun s scope => do
        return mkApp L (← tupleOf (← usedVars scope s)).2
      | throwError "plato: round64 lost its place"
    mkLambdaFVars #[L] body
  -- Pass 3: the term after the step.
  let some after ← replaceFirstOp (e := before) fun s _ => return rnd s
    | throwError "plato: round64 lost its place"
  let R := mkConst rule
  let β ← inferType before
  let ok ← withLocalDecl `g .default γ fun g => do
    mkLambdaFVars #[g] (← mkEqRefl (rhs.beta #[g]))
  let hPre ← mkExpectedTypeHint (← mkEqRefl before) (← mkEq before (mkApp ctx lhs))
  let hPost ← mkExpectedTypeHint (← mkEqRefl after) (← mkEq after (mkApp ctx rhs))
  let step := mkAppN (mkConst ``ApproxStep.mk) #[R, β, before, after, γ, ctx, lhs, rhs, ok, hPre, hPost]
  let cert := mkAppN (mkConst ``Cert.approx) #[β, before, after, R, toExpr place, step]
  return some (after, cert)

/-- `plato_approx NAME := PREV by round64` rounds every real `+ - * /` in `PREV` to Float64,
innermost first, with one `Round64` step per place; `round32` does the same with `Round32`. -/
syntax (name := platoApprox) (docComment)? "plato_approx " ident " := " ident " by " ident : command

@[command_elab platoApprox]
def elabPlatoApprox : CommandElab := fun stx => do
  let name := stx[2].getId
  let prev := stx[4].getId
  let (rule, e, m) ← match stx[6].getId with
    | `round64 => pure (``Round64, 11, 52)
    | `round32 => pure (``Round32, 8, 23)
    | r => throwError "plato: unknown approximation strategy {r}"
  liftTermElabM do
    let info ← getConstInfoDefn prev
    let mut term := info.value
    let mut steps : Array Expr := #[]
    while true do
      let some (after, step) ← roundStep rule e m term | break
      steps := steps.push step
      term := after
    if steps.isEmpty then throwError "plato: nothing to round in {prev}"
    addStageDef name info.type term
    addStageDoc name stx[0]
    -- The local chain: PREV, its value, the steps, then NAME, joined by `Cert.trans`.
    let toVal ← mkAppM ``Cert.exact #[← mkExpectedTypeHint (← mkEqRefl (mkConst prev))
      (← mkEq (mkConst prev) info.value)]
    let toName ← mkAppM ``Cert.exact #[← mkExpectedTypeHint (← mkEqRefl term)
      (← mkEq term (mkConst name))]
    let mut chain := toVal
    for s in steps.push toName do
      chain ← mkAppM ``Cert.trans #[chain, s]
    addStageChain name prev chain

end Plato
