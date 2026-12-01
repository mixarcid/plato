import Plato.Session
import Plato.TimeStep

/-!
The approximation stage `plato_limit NAME := PREV at h, hpos by d₁, d₂, …`: replaces the
`HasLim0` occurrences of `PREV`, in order, by the value at `h` (`forward`) or at `-h`
(`backward`), recording one `Limit` use per place. `h` and the proof `hpos : 0 < h` are terms
over `PREV`'s arguments. See `Limit dt` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Command

/-- Rebuilds `e` with its first subterm satisfying `p`, in pre-order from the left, replaced by
`r` of it, looking under binders. Returns `none` if there is none. -/
partial def replaceFirst (p : Expr → Bool) (r : Expr → Expr) (e : Expr) : Option Expr :=
  if p e then some (r e) else
  match e with
  | .app f a => (replaceFirst p r f).map (.app · a) <|> (replaceFirst p r a).map (.app f ·)
  | .lam n t b bi => (replaceFirst p r b).map (.lam n t · bi)
  | .forallE n t b bi =>
    (replaceFirst p r t).map (.forallE n · b bi) <|> (replaceFirst p r b).map (.forallE n t · bi)
  | .letE n t v b nd =>
    (replaceFirst p r v).map (.letE n t · b nd) <|> (replaceFirst p r b).map (.letE n t v · nd)
  | .mdata d b => (replaceFirst p r b).map (.mdata d ·)
  | _ => none

/-- `plato_limit NAME := PREV at h, hpos by d₁, d₂, …` replaces the `i`-th `HasLim0 E L` in
`PREV` by `E h = L` if `dᵢ` is `forward`, or `E (-h) = L` if `backward`, each one `Limit` step
whose scope is `⟨h, hpos⟩ : {h : ℝ // 0 < h}`. -/
syntax (name := platoLimit) (docComment)? "plato_limit " ident " := " ident " at " term ", " term
  " by " ident,+ : command

@[command_elab platoLimit]
def elabPlatoLimit : CommandElab := fun stx => do
  let name := stx[2].getId
  let prev := stx[4].getId
  let dirs := stx[10].getSepArgs.map (·.getId)
  liftTermElabM do
    let info ← getConstInfoDefn prev
    let isLim (e : Expr) := e.isAppOfArity ``HasLim0 3
    let γ := (← inferType (mkConst ``Limit.lhs)).bindingDomain!
    let α ← mkArrow γ (← whnfR (← inferType (mkConst ``Limit.lhs)).bindingBody!)
    let β := info.type
    let mut term := info.value
    let mut steps : Array Expr := #[]
    for d in dirs do
      let (rhsC, okC) ← match d with
        | `forward => pure (``Limit.fwd, ``Limit.ok_fwd)
        | `backward => pure (``Limit.bwd, ``Limit.ok_bwd)
        | _ => throwError "plato_limit: {d} is neither forward nor backward"
      let rhsVal := (← getConstInfoDefn rhsC).value
      let before := term
      let (ctx, after, place) ← lambdaTelescope before fun xs body => do
        let h ← Term.elabTermEnsuringType stx[6] (mkConst ``Real)
        let hpos ← Term.elabTerm stx[8] none
        Term.synthesizeSyntheticMVarsNoPostponing
        let h ← instantiateMVars h
        let hg ← mkAppOptM ``Subtype.mk #[none, none, h, ← instantiateMVars hpos]
        let ctx ← withLocalDecl `L .default α fun L => do
          let some b := replaceFirst isLim (fun e => mkAppN (mkApp L hg) e.getAppArgs) body
            | throwError "plato_limit: no HasLim0 left in {prev}"
          mkLambdaFVars #[L] (← mkLambdaFVars xs b)
        -- `E h = L` (or `E (-h) = L`), with `E` applied: `rhsVal hg n E L`, with `hg.1` read as `h`.
        let replace (e : Expr) : Expr :=
          let res := rhsVal.beta (#[hg] ++ e.getAppArgs)
          let arg := (res.getArg! 1).appArg!.replace fun t =>
            if t.isAppOfArity ``Subtype.val 3 && t.appArg! == hg then some h else none
          mkApp3 res.getAppFn (res.getArg! 0) ((e.getArg! 1).beta #[arg]) (res.getArg! 2)
        let some b := replaceFirst isLim replace body | unreachable!
        return (ctx, ← mkLambdaFVars xs b, s!"{d} at {← ppExpr h}")
      let lhs := mkConst ``Limit.lhs
      let rhs := mkConst rhsC
      let hPre ← mkExpectedTypeHint (← mkEqRefl before) (← mkEq before (mkApp ctx lhs))
      let hPost ← mkExpectedTypeHint (← mkEqRefl after) (← mkEq after (mkApp ctx rhs))
      let step := mkAppN (mkConst ``ApproxStep.mk)
        #[mkConst ``Limit, β, before, after, γ, ctx, lhs, rhs, mkConst okC, hPre, hPost]
      steps := steps.push (mkAppN (mkConst ``Cert.approx) #[β, before, after, mkConst ``Limit,
        toExpr place, step])
      term := after
    if (replaceFirst isLim id term).isSome then
      throwError "plato_limit: HasLim0 is left in {name}; give one direction per occurrence"
    addStageDef name info.type term
    addStageDoc name stx[0]
    let toVal ← mkAppM ``Cert.exact #[← mkExpectedTypeHint (← mkEqRefl (mkConst prev))
      (← mkEq (mkConst prev) info.value)]
    let toName ← mkAppM ``Cert.exact #[← mkExpectedTypeHint (← mkEqRefl term)
      (← mkEq term (mkConst name))]
    let mut chain := toVal
    for s in steps.push toName do
      chain ← mkAppM ``Cert.trans #[chain, s]
    addStageChain name prev chain

end Plato
