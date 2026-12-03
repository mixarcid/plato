import Plato.Loop
import Plato.Session

/-!
The branch-free guard. `plato_flag NAME := PREV` rewrites a guarded loop, which stops stepping
once its test fails, into a loop that keeps stepping and `and`s the test into its flag. The two
differ only in a state the view does not read. See `guard_flag` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Command

/-- Replaces every `Prod.snd q` in `e` by `s`. Returns `none` if `q` is still used another way. -/
def abstractSnd (e q s : Expr) : Option Expr :=
  let e' := e.replace fun t =>
    if t.isAppOfArity ``Prod.snd 3 && t.appArg! == q then some s else none
  if e'.containsFVar q.fvarId! then none else some e'

/-- `plato_flag NAME := PREV`: `PREV`'s body is a loop
`range lo hi (b, s) (fun i q => if P q.2 = true then (q.1, f i q.2) else (false, q.2))`, and `NAME`'s
is `range lo hi (b, s) (fun i q => (q.1 && P q.2, f i q.2))`. They end with the same flag, and with
the same state when it is true (`Loop.range_guard_flag`), so they are equal under a view that
ignores the state when the flag is false. Exact under the view; `NAME.view` is `PREV.view`. -/
syntax (name := platoFlag) (docComment)? "plato_flag " ident " := " ident : command

@[command_elab platoFlag]
def elabPlatoFlag : CommandElab := fun stx => do
  let name := stx[2].getId
  let prev := stx[4].getId
  liftTermElabM do
    let info ← getConstInfoDefn prev
    let (val, nargs) ← lambdaTelescope info.value fun xs body => do
      let_expr Loop.range S lo hi init fn := body
        | throwError "plato_flag: {prev}'s body is not a loop"
      let_expr Prod.mk _ St _ _ := init | throwError "plato_flag: the loop's state is not a pair"
      let .lam ni ti (.lam nq tq fb _) _ := fn | throwError "plato_flag: the loop body is not a lambda"
      let (P, f) ← withLocalDecl ni .default ti fun i => withLocalDecl nq .default tq fun q => do
        let e := fb.instantiateRev #[i, q]
        let_expr ite _ c d th el := e | throwError "plato_flag: the loop body is not an if"
        let_expr Eq _ c tr := c | throwError "plato_flag: the test is not `_ = true`"
        unless tr.isConstOf ``Bool.true do throwError "plato_flag: the test is not `_ = true`"
        let_expr Prod.mk _ _ ok x := th | throwError "plato_flag: the then branch is not a pair"
        unless ← isDefEq ok (← mkAppM ``Prod.fst #[q]) do
          throwError "plato_flag: the then branch changes the flag"
        unless ← isDefEq el (← mkAppM ``Prod.mk #[mkConst ``Bool.false, ← mkAppM ``Prod.snd #[q]]) do
          throwError "plato_flag: the else branch is not `(false, q.2)`"
        withLocalDecl `s .default St fun sv => do
          let some c' := abstractSnd c q sv | throwError "plato_flag: the test reads the flag"
          let some x' := abstractSnd x q sv | throwError "plato_flag: the step reads the flag"
          unless (abstractSnd d q sv).isSome do
            throwError "plato_flag: the test's instance reads the flag"
          return (← mkLambdaFVars #[sv] c', ← mkLambdaFVars #[i, sv] x')
      let fn' ← withLocalDecl ni .default ti fun i => withLocalDecl nq .default tq fun q => do
        let snd ← mkAppM ``Prod.snd #[q]
        let ok ← mkAppM ``and #[← mkAppM ``Prod.fst #[q], (P.beta #[snd])]
        mkLambdaFVars #[i, q] (← mkAppM ``Prod.mk #[ok, f.beta #[i, snd]])
      let body' := mkAppN (mkConst ``Loop.range [← getDecLevel S]) #[S, lo, hi, init, fn']
      return ((← mkLambdaFVars xs body'), xs.size)
    addStageDef name info.type val
    addStageDoc name stx[0]
    let prevView := mkConst (prev ++ `view)
    addStageDef (name ++ `view) (← inferType prevView) prevView
    -- `PREV.view PREV = PREV.view NAME`, argument by argument, through `view_guard_flag`.
    let env ← getEnv
    let unfold (e : Expr) : MetaM Expr := do
      Core.betaReduce (← deltaExpand e fun n =>
        n == prev || n == name || (n.getString! == "view" && env.contains n))
    let lhs ← unfold (mkApp prevView (mkConst prev))
    let rhs ← unfold (mkApp prevView (mkConst name))
    let pf ← lambdaBoundedTelescope lhs nargs fun xs l => do
      unless xs.size == nargs do throwError "plato_flag: the view does not keep the arguments"
      let r := (rhs.beta xs).headBeta
      let A := (info.value.beta xs).headBeta
      let B := (val.beta xs).headBeta
      -- Syntactic: `kabstract` would try definitional unfolding against every inner loop.
      let Vl := (l.replace fun u => if u == A then some (mkFVar ⟨`plato_flag_hole⟩) else none)
      let Vr := (r.replace fun u => if u == B then some (mkFVar ⟨`plato_flag_hole⟩) else none)
      let Vl := Vl.abstract #[mkFVar ⟨`plato_flag_hole⟩]
      let Vr := Vr.abstract #[mkFVar ⟨`plato_flag_hole⟩]
      unless Vl.hasLooseBVars && Vl == Vr do
        throwError "plato_flag: the view does not read the result as a whole"
      let_expr Loop.range S lo hi init fn := A | throwError "plato_flag: internal"
      let_expr Prod.mk _ St b s := init | throwError "plato_flag: internal"
      let V := Expr.lam `r S Vl .default
      -- The view ignores the state when the flag is false: checked by evaluation.
      let hVTy ← withLocalDecl `s .default St fun s₁ => withLocalDecl `s' .default St fun s₂ => do
        let v₁ := V.beta #[← mkAppM ``Prod.mk #[mkConst ``Bool.false, s₁]]
        let v₂ := V.beta #[← mkAppM ``Prod.mk #[mkConst ``Bool.false, s₂]]
        mkForallFVars #[s₁, s₂] (← mkEq v₁ v₂)
      let hV ← mkFreshExprMVar hVTy
      let gs ← Tactic.run hV.mvarId! do
        Tactic.evalTactic (← `(tactic| (intro _ _; simp only [Prod.map_fst, Prod.map_snd, id_eq,
          Bool.false_eq_true, ↓reduceIte])))
      unless gs.isEmpty do throwError "plato_flag: the view reads the state when the flag is false"
      let hV ← instantiateMVars hV
      -- `range_guard_flag`, instantiated at `A`'s loop.
      let .lam ni ti (.lam nq tq fb _) _ := fn | throwError "plato_flag: internal"
      let agree ← withLocalDecl ni .default ti fun i => withLocalDecl nq .default tq fun q => do
        let e := fb.instantiateRev #[i, q]
        let_expr ite _ c d _ _ := e | throwError "plato_flag: internal"
        let_expr Eq _ c _ := c | throwError "plato_flag: internal"
        let_expr Prod.mk _ _ _ x := e.appFn!.appArg! | throwError "plato_flag: internal"
        withLocalDecl `s .default St fun sv => do
          let some c' := abstractSnd c q sv | throwError "plato_flag: internal"
          let some x' := abstractSnd x q sv | throwError "plato_flag: internal"
          let some d' := abstractSnd d q sv | throwError "plato_flag: internal"
          let P ← mkLambdaFVars #[sv] c'
          let f ← mkLambdaFVars #[i, sv] x'
          let dv ← mkLambdaFVars #[sv] d'
          pure (mkAppN (mkConst ``Loop.range_guard_flag [← getDecLevel St]) #[St, lo, hi, b, s, P, dv, f])
      let mut pf ← mkAppM ``Loop.view_guard_flag #[V, hV, agree]
      for x in xs.reverse do
        pf ← mkFunExt (← mkLambdaFVars #[x] pf)
      return pf
    let eqTy ← mkEq (mkApp prevView (mkConst prev)) (mkApp prevView (mkConst name))
    addStageThm (name ++ `eq) eqTy (← mkExpectedTypeHint pf eqTy)
    let certTy ← mkAppM ``Cert #[← certStart prev, mkApp (mkConst (name ++ `view)) (mkConst name)]
    let cert ← mkAppM ``Cert.trans #[mkConst (prev ++ `cert), ← mkAppM ``Cert.exact #[mkConst (name ++ `eq)]]
    addStageDef (name ++ `cert) certTy (← mkExpectedTypeHint cert certTy)

end Plato
