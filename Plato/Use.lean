import Plato.Session

/-!
Reusing a compiled function. `plato_use NAME := PREV using C` replaces a call in `PREV` that is
an instance of the start of `C`'s chain by `C` itself, read through `C`'s view, and joins `C`'s
certificate at that place through `Cert.map`. Also the conv tactic `inline_let x`, which
substitutes the value of the `let` named `x` into its body. See `use_compiled` in
`docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Tactic Command

/-- `inline_let x` replaces `let x := v; b` by `b` with `v` for `x`. Exact, by definition. -/
syntax (name := inlineLet) "inline_let " ident : conv

@[tactic inlineLet]
def evalInlineLet : Tactic := fun stx => do
  let n := stx[1].getId
  let lhs ← Conv.getLhs
  let lhs ← instantiateMVars lhs
  let target (e : Expr) : Bool := match e with
    | .letE n' .. => n'.eraseMacroScopes == n.eraseMacroScopes
    | _ => false
  let some _ := lhs.find? target | throwError "inline_let: no let named {n}"
  let lhs' := lhs.replace fun e => match e with
    | .letE _ _ v b _ => if target e then some (b.instantiate1 v) else none
    | _ => none
  Conv.changeLhs lhs'

/-- A value to bind by a `let`: its name, the variable standing for it, its type and value. -/
abbrev Binding := Name × Expr × Expr × Expr

/-- Finds the first subterm of `e`, in pre-order and under binders, that is an instance
`start xs` of the function `start`, with each proof argument found among the hypotheses in
scope or else proven by `prove`. Rebuilds `e` with that subterm replaced by `rep xs`. `rep` may also return a binding: its
variable, free in the replacement, is bound by a `let` before the nearest `let` whose value
contains the call. -/
partial def replaceCall (start : Expr) (head : Name)
    (rep : Array Expr → MetaM (Expr × Option Binding))
    (prove : Expr → MetaM (Option Expr) := fun _ => pure none) (e : Expr) :
    MetaM (Option (Expr × Option Binding)) := do
  -- A pending binding may not leave the scope of a variable it mentions.
  let pass (x : Expr) (bind : Option Binding) : MetaM (Option Binding) := do
    if let some (_, _, yty, yv) := bind then
      if yv.containsFVar x.fvarId! || yty.containsFVar x.fvarId! then
        throwError "plato_use: the call depends on a variable bound between it and a let"
    return bind
  match e with
  | .lam n ty b bi =>
    withLocalDecl n bi ty fun x => do
      let some (b', bind) ← replaceCall start head rep prove (b.instantiate1 x) | return none
      return some (← mkLambdaFVars #[x] b', ← pass x bind)
  | .letE n ty v b nd =>
    if let some (v', bind) ← replaceCall start head rep prove v then
      match bind with
      | some (yn, y, yty, yv) =>
        return some (.letE yn yty yv (.letE n ty (v'.abstract #[y]) (b.liftLooseBVars 1 1) nd) false,
          none)
      | none => return some (.letE n ty v' b nd, none)
    withLocalDecl n .default ty fun x => do
      let some (b', bind) ← replaceCall start head rep prove (b.instantiate1 x) | return none
      return some (.letE n ty v (b'.abstract #[x]) nd, ← pass x bind)
  | .app .. =>
    if e.getAppFn.isConstOf head then
      if let some xs ← matchStart e then
        return some (← rep xs)
    let fn := e.getAppFn
    let args := e.getAppArgs
    for i in [:args.size] do
      if let some (a', bind) ← replaceCall start head rep prove args[i]! then
        return some (mkAppN fn (args.set! i a'), bind)
    return none
  | .mdata d b =>
    let some (b', bind) ← replaceCall start head rep prove b | return none
    return some (.mdata d b', bind)
  | _ => return none
where
  /-- The arguments `xs` with `start xs` definitionally equal to `e`, if any. -/
  matchStart (e : Expr) : MetaM (Option (Array Expr)) := do
    -- The call may leave out trailing arguments, such as a point index for a function result.
    let n ← forallTelescopeReducing (← inferType start) fun xs _ => pure xs.size
    for k' in [:n + 1] do
      if let some xs ← matchWith e (n - k') then return some xs
    return none
  /-- The first `k` arguments `xs` with `start xs` definitionally equal to `e`, if any. -/
  matchWith (e : Expr) (k : Nat) : MetaM (Option (Array Expr)) := do
    let s ← saveState
    let (mvs, _, _) ← forallMetaTelescopeReducing (← inferType start) (some k)
    if ← isDefEq (← inferType (start.beta mvs)) (← inferType e) <&&> isDefEq (start.beta mvs) e then
      for mv in mvs do
        let mv' ← instantiateMVars mv
        if mv'.isMVar then
          let ty ← instantiateMVars (← inferType mv')
          unless ← isProp ty do s.restore; return none
          let hyp ← (← getLCtx).findDeclRevM? fun d => do
            if d.isImplementationDetail then return none
            if ← isDefEq d.type ty then return some d.toExpr else return none
          let hyp ← match hyp with
            | some h => pure (some h)
            | none => prove ty
          let some h := hyp | s.restore; return none
          mv'.mvarId!.assign h
      let xs ← mvs.mapM instantiateMVars
      if xs.any (·.hasExprMVar) then s.restore; return none
      return some xs
    s.restore
    return none

/-- `plato_use NAME := PREV using C` replaces the first call in `PREV` that is an instance
`START xs` of the start of `C`'s chain by `C xs` read through `C`'s view, with `C xs` bound by a
`let` before the nearest enclosing `let`. Proof arguments of `START` are found among the
hypotheses in scope, or else proven by the tactic after `by`. The certificate joins `C`'s chain, mapped through the context of the call;
its rule uses become `NAME`'s. -/
syntax (name := platoUse) (docComment)? "plato_use " ident " := " ident " using " ident
  (" by " Lean.Parser.Tactic.tacticSeq)? : command

@[command_elab platoUse]
def elabPlatoUse : CommandElab := fun stx => do
  let name := stx[2].getId
  let prev := stx[4].getId
  let c := stx[6].getId
  let tac? := if stx[7].getNumArgs > 0 then some stx[7][1] else none
  liftTermElabM do
    -- Proves a proof argument of the start by the tactic, if one is given.
    let prove (ty : Expr) : MetaM (Option Expr) := do
      let some tac := tac? | return none
      let s ← saveState
      try
        let g ← mkFreshExprMVar ty
        let gs ← (Tactic.run g.mvarId! (Tactic.evalTactic tac)).run'
        unless gs.isEmpty do s.restore; return none
        let pf ← instantiateMVars g
        if pf.hasExprMVar then s.restore; return none
        return some pf
      catch _ => s.restore; return none
    let info ← getConstInfoDefn prev
    let start ← certStart c
    let β' ← inferType start
    -- The function called by the start, through stage constants (those with a certificate).
    let head ← lambdaTelescope start fun _ b => do
      let env ← getEnv
      let b ← Core.betaReduce (← deltaExpand b fun n => env.contains (n ++ `cert))
      -- A function result is eta-expanded: look through its lambdas.
      let b ← lambdaTelescope b fun _ b => pure b
      let some h := b.getAppFn.constName? | throwError "plato_use: {c}'s start is not a call"
      pure h
    let cView := mkConst (c ++ `view)
    let cEnd := mkApp cView (mkConst c)
    -- The context of the call, `Φ g`, and the new body.
    let res ← withLocalDecl `g .default β' fun g => do
      let some (body', _) ← replaceCall start head (fun xs => pure (mkAppN g xs, none)) prove info.value
        | throwError "plato_use: no instance of {c}'s start in {prev}"
      let Φ ← mkLambdaFVars #[g] body'
      let some (val, bind) ← replaceCall start head (fun xs => do
          let call := mkAppN (mkConst c) xs
          let full ← Core.betaReduce (← deltaExpand (mkAppN cEnd xs) fun n =>
            n.getString! == "view")
          let y := mkFVar (← mkFreshFVarId)
          let w := (← kabstract full call).instantiate1 y
          pure (w, some (`r, y, ← inferType call, call))) prove info.value
        | throwError "plato_use: no instance of {c}'s start in {prev}"
      if bind.isSome then throwError "plato_use: the call is not inside the value of a let"
      pure (Φ, val)
    let (Φ, val) := res
    addStageDef name info.type val
    addStageDoc name stx[0]
    let prevView := mkConst (prev ++ `view)
    addStageDef (name ++ `view) (← inferType prevView) prevView
    let β ← inferType (mkConst prev)
    let mapFn ← withLocalDecl `g .default β' fun g => do
      mkLambdaFVars #[g] (mkApp prevView (Φ.beta #[g]))
    let mapped := mkAppN (mkConst ``Cert.map) #[β', ← inferType (mkApp prevView (mkConst prev)),
      mapFn, start, cEnd, mkConst (c ++ `cert)]
    let startPrev ← certStart prev
    let reach := mkApp prevView (mkConst prev)
    let finish := mkApp (mkConst (name ++ `view)) (mkConst name)
    let cert := mkAppN (mkConst ``Cert.trans) #[← inferType reach, startPrev, reach, finish,
      mkConst (prev ++ `cert), mapped]
    let certTy ← mkAppM ``Cert #[startPrev, finish]
    addStageDef (name ++ `cert) certTy (← mkExpectedTypeHint cert certTy)

end Plato
