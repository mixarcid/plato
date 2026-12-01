import Plato.Certificate

/-!
The compilation session: commands that build a compilation one stage at a time.

Each stage `NAME` is a definition with three companions: `NAME.eq` (for exact stages, the proof
that it equals the previous stage), `NAME.view` (a map from its type back to the type of the
starting function) and `NAME.cert : Cert START (NAME.view NAME)`. See "The compilation session"
in `docs/SPEC.md`.
-/

namespace Plato

open Lean Meta Elab Tactic Command

/-- Adds a noncomputable definition, failing if the type or value has metavariables. -/
def addStageDef (n : Name) (ty val : Expr) : MetaM Unit := do
  let ty ← instantiateMVars ty
  let val ← instantiateMVars val
  if ty.hasMVar || val.hasMVar then
    throwError "plato: the stage {n} has unassigned metavariables:{indentExpr val}"
  addDecl <| .defnDecl {
    name := n, levelParams := [], type := ty, value := val
    hints := .regular (getMaxHeight (← getEnv) val + 1), safety := .safe }
  modifyEnv (addNoncomputable · n)

/-- Adds a theorem; the kernel checks the proof. -/
def addStageThm (n : Name) (ty val : Expr) : MetaM Unit := do
  let ty ← instantiateMVars ty
  let val ← instantiateMVars val
  addDecl <| .thmDecl { name := n, levelParams := [], type := ty, value := val }

/-- Runs the conv tactic `tac` on `e`. Returns the new term and a proof of `e = new`, or `none`
when the tactic fails or changes nothing. -/
def convPart (tac : Syntax) (e : Expr) : TacticM (Option (Expr × Expr)) := do
  let s ← saveState
  try
    let (e', pf) ← Conv.convert e (evalTactic tac)
    let e' ← instantiateMVars e'
    if e' == e then
      s.restore
      return none
    return some (e', ← instantiateMVars pf)
  catch _ =>
    s.restore
    return none

/-- Runs `tac` through a telescope of `fun` and `let` binders: on each let value and on the final
body separately, with let-bound variables seen as plain variables. Returns the new term and,
if anything changed, a proof that it equals `e`, rebuilt by `funext` and congruence. -/
partial def rewriteTele (tac : Syntax) (e : Expr) : TacticM (Expr × Option Expr) := do
  match e with
  | .lam n ty b bi =>
    withLocalDecl n bi ty fun x => do
      let (b', pb?) ← rewriteTele tac (b.instantiate1 x)
      let e' ← mkLambdaFVars #[x] b'
      match pb? with
      | none => return (e', none)
      | some pb => return (e', some (← mkFunExt (← mkLambdaFVars #[x] pb)))
  | .letE n ty v b nondep =>
    let (v', pv?) := match ← convPart tac v with
      | some (v', pv) => (v', some pv)
      | none => (v, none)
    withLocalDecl n .default ty fun x => do
      let (b', pb?) ← rewriteTele tac (b.instantiate1 x)
      let fOld ← mkLambdaFVars #[x] (b.instantiate1 x)
      let fNew ← mkLambdaFVars #[x] b'
      let e' := Expr.letE n ty v' fNew.bindingBody! nondep
      if pv?.isNone && pb?.isNone then return (e', none)
      let pf ← match pb? with
        | some pb => mkFunExt (← mkLambdaFVars #[x] pb)
        | none => mkEqRefl fOld
      let pv ← match pv? with
        | some pv => pure pv
        | none => mkEqRefl v
      -- `(fun x => b) v` is `let x := v; b` up to zeta reduction, which the kernel accepts.
      return (e', some (← mkExpectedTypeHint (← mkCongr pf pv) (← mkEq e e')))
  | _ =>
    match ← convPart tac e with
    | some (e', p) => return (e', some p)
    | none => return (e, none)

/-- Attaches the stage command's doc comment, if any, to the stage definition. -/
def addStageDoc (n : Name) (doc? : Syntax) : TermElabM Unit := do
  if let some doc := doc?.getOptional? then
    addDocStringCore n (← getDocStringText ⟨doc⟩)

/-- The starting function of a stage's certificate: `START` in `NAME.cert : Cert START _`. -/
def certStart (prev : Name) : MetaM Expr := do
  let ty ← whnfR (← inferType (mkConst (prev ++ `cert)))
  let some start := ty.getAppArgs[1]? | throwError "plato: {prev}.cert is not a certificate"
  return start

/-- Finishes a stage `NAME` that keeps the type of `PREV`, given a local chain `Cert PREV NAME`:
adds `NAME.view` (the previous view) and `NAME.cert`, the previous certificate joined with the
chain mapped through the view. -/
def addStageChain (name prev : Name) (chain : Expr) : MetaM Unit := do
  let prevView := mkConst (prev ++ `view)
  addStageDef (name ++ `view) (← inferType prevView) prevView
  let certTy ← mkAppM ``Cert #[← certStart prev, mkApp (mkConst (name ++ `view)) (mkConst name)]
  let cert ← mkAppM ``Cert.trans #[mkConst (prev ++ `cert), ← mkAppM ``Cert.map #[prevView, chain]]
  addStageDef (name ++ `cert) certTy (← mkExpectedTypeHint cert certTy)

/-- `plato_start NAME := f` starts a compilation at `f`. `NAME` is `f` eta-expanded and beta-reduced, its view
is the identity, and its certificate is the empty chain. -/
syntax (name := platoStart) (docComment)? "plato_start " ident " := " term : command

/-- `plato_stage NAME := PREV by tac` runs the conv tactic `tac` through the telescope of
`PREV`'s body and defines `NAME`, `NAME.eq : PREV = NAME`, `NAME.view` and `NAME.cert`. -/
syntax (name := platoStage) (docComment)? "plato_stage " ident " := " ident " by " Lean.Parser.Tactic.Conv.convSeq :
  command

/-- `plato_restrict NAME := PREV via G` changes the inputs: `G` is a function that calls `PREV`
on encoded inputs. The certificate is carried through `fun f => G[PREV := f]` by `Cert.map`. -/
syntax (name := platoRestrict) (docComment)? "plato_restrict " ident " := " ident " via " term : command

/-- `plato_view NAME := PREV as V` takes a view off the result. `V` is a lambda over `PREV`'s
leading arguments and a value, and `PREV`'s body must be `V xs e` up to eta; `NAME` is `fun xs => e`, and
`V` joins the view. `V` may contain holes `_`, filled from `PREV`'s body. Exact; the
certificate is `PREV`'s, by `rfl`. -/
syntax (name := platoView) (docComment)? "plato_view " ident " := " ident " as " term : command

@[command_elab platoStart]
def elabPlatoStart : CommandElab := fun stx => do
  let name := stx[2].getId
  liftTermElabM do
    let f ← Term.elabTerm stx[4] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let f ← instantiateMVars f
    let ty ← inferType f
    addStageDef name ty (← lambdaTelescope (← etaExpand f) fun xs b => mkLambdaFVars xs b.headBeta)
    addStageDoc name stx[0]
    addStageDef (name ++ `view) (← mkArrow ty ty) (.lam `x ty (.bvar 0) .default)
    let self := mkConst name
    let viewSelf := mkApp (mkConst (name ++ `view)) self
    let certTy ← mkAppM ``Cert #[self, viewSelf]
    let cert ← mkExpectedTypeHint (← mkAppM ``Cert.exact #[← mkEqRefl self]) certTy
    addStageDef (name ++ `cert) certTy cert

@[command_elab platoStage]
def elabPlatoStage : CommandElab := fun stx => do
  let name := stx[2].getId
  let prev := stx[4].getId
  let tac := stx[6]
  liftTermElabM do
    let info ← getConstInfoDefn prev
    let goal ← mkFreshExprMVar (mkConst ``True)
    let result ← IO.mkRef (none : Option (Expr × Option Expr))
    discard <| Tactic.run goal.mvarId! do
      result.set (some (← rewriteTele tac info.value))
      closeMainGoal `plato (mkConst ``True.intro)
    let some (val, some pf) ← result.get
      | throwError "plato: the tactic made no progress on {prev}"
    addStageDef name info.type val
    addStageDoc name stx[0]
    let eqTy ← mkEq (mkConst prev) (mkConst name)
    addStageThm (name ++ `eq) eqTy (← mkExpectedTypeHint pf eqTy)
    addStageChain name prev (← mkAppM ``Cert.exact #[mkConst (name ++ `eq)])

@[command_elab platoRestrict]
def elabPlatoRestrict : CommandElab := fun stx => do
  let name := stx[2].getId
  let prev := stx[4].getId
  liftTermElabM do
    let info ← getConstInfoDefn prev
    unless ← isDefEq (mkConst (prev ++ `view)) (.lam `x info.type (.bvar 0) .default) do
      throwError "plato: restriction needs {prev}.view to be the identity; restrict earlier"
    let g ← Term.elabTerm stx[6] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let g ← instantiateMVars g
    let ty' ← inferType g
    let Φ := Expr.lam `f info.type (← kabstract g (mkConst prev)) .default
    let val ← Core.betaReduce (g.replace fun t => if t == mkConst prev then some info.value else none)
    addStageDef name ty' val
    addStageDoc name stx[0]
    addStageDef (name ++ `view) (← mkArrow ty' ty') (.lam `x ty' (.bvar 0) .default)
    let start := (mkApp Φ (← certStart prev)).headBeta
    let certTy ← mkAppM ``Cert #[start, mkApp (mkConst (name ++ `view)) (mkConst name)]
    let mapped ← mkAppM ``Cert.map #[Φ, mkConst (prev ++ `cert)]
    let reach := mkApp Φ (mkApp (mkConst (prev ++ `view)) (mkConst prev))
    let step ← mkAppM ``Cert.exact #[← mkExpectedTypeHint (← mkEqRefl reach)
      (← mkEq reach (mkConst name))]
    let cert ← mkAppM ``Cert.trans #[mapped, step]
    addStageDef (name ++ `cert) certTy (← mkExpectedTypeHint cert certTy)

@[command_elab platoView]
def elabPlatoView : CommandElab := fun stx => do
  let name := stx[2].getId
  let prev := stx[4].getId
  liftTermElabM do
    let info ← getConstInfoDefn prev
    let V ← Term.elabTerm stx[6] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let V ← instantiateMVars V
    -- The number of `PREV`'s arguments that `V` takes before the value: its lambdas but one.
    let arity ← lambdaTelescope V fun xs _ => pure (xs.size - 1)
    let val ← lambdaBoundedTelescope info.value arity fun xs b => do
      unless xs.size == arity do throwError "plato_view: {prev} has fewer than {arity} arguments"
      let e ← mkFreshExprMVar (← whnf (← inferType (mkAppN V xs))).bindingDomain!
      unless ← isDefEq (mkAppN V (xs.push e)).headBeta b do
        throwError "plato_view: the body of {prev} is not of the form V xs e:{indentExpr b}"
      mkLambdaFVars xs (← instantiateMVars e)
    -- Holes `_` in `V` are filled by the match above, as the fallback of a guard.
    let V ← instantiateMVars V
    let ty ← inferType val
    addStageDef name ty val
    addStageDoc name stx[0]
    let prevView := mkConst (prev ++ `view)
    let view ← withLocalDecl `g .default ty fun g => do
      let inner ← forallBoundedTelescope ty arity fun xs _ => do
        mkLambdaFVars xs (mkApp (mkAppN V xs) (mkAppN g xs)).headBeta
      mkLambdaFVars #[g] (mkApp prevView inner)
    addStageDef (name ++ `view) (← mkArrow ty (← inferType prevView).bindingBody!) view
    let certTy ← mkAppM ``Cert #[← certStart prev, mkApp (mkConst (name ++ `view)) (mkConst name)]
    addStageDef (name ++ `cert) certTy (← mkExpectedTypeHint (mkConst (prev ++ `cert)) certTy)

end Plato
