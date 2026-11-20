import Plato.Gradient
import Plato.Deriv

/-!
`pair_force hd using c`, the conv tactic that computes minus the gradient of a pair sum with
`neg_grad_pair_sum`. See `pair_force` in `docs/TRANSFORMATIONS.md` and "Gradients" in
`docs/SPEC.md`.
-/

namespace Plato

open Lean Meta Elab Tactic

/-- The first subterm `-(∇ F x)` of `e`. -/
def negGradient? (e : Expr) : Option Expr :=
  e.find? fun s => s.isAppOfArity ``Neg.neg 3 && (s.getArg! 2).isAppOf ``gradient

/-- The first subterm `‖P i - P j‖ ^ 2` of `e`, for the variables `i` and `j`. -/
def pairDistSq? (i j e : Expr) : Option Expr :=
  e.find? fun s => s.isAppOfArity ``HPow.hPow 6 && (s.getArg! 5).nat? == some 2 &&
    (let n := s.getArg! 4
     n.isAppOfArity ``Norm.norm 3 && (let d := n.getArg! 2
       d.isAppOfArity ``HSub.hSub 6 && (d.getArg! 4).isApp && (d.getArg! 4).appArg! == i &&
         (d.getArg! 5).isApp && (d.getArg! 5).appArg! == j))

/-- `pair_force hd using c` rewrites the first `-(∇ F x)` whose `F` is a pair sum
`fun x => ∑ i, ∑ j with i < j, φ i j (‖P i - P j‖ ^ 2)` over unflattened points, at flattened
points `pos`, to the flattening of `∑ i, ∑ j with i < j, (Pi.single i f - Pi.single j f)` with
`f = c i j t • (pos i - pos j)` and `t = ‖pos i - pos j‖ ^ 2`. `hd : ∀ i j, i < j → pos i ≠ pos j`.
The derivative of `φ i j` comes from `grad_symbolic` and is proven equal to `-c i j t / 2` by
`field_simp` and `ring`. Exact. -/
syntax (name := pairForce) "pair_force " ident " using " term : conv

@[tactic pairForce]
def evalPairForce : Tactic := fun stx => withMainContext do
  let hd := stx[1]
  let lhs ← instantiateMVars (← Conv.getLhs)
  let some ng := negGradient? lhs | throwError "pair_force: no -(∇ F x) in the term"
  let grad := ng.getArg! 2
  let gargs := grad.getAppArgs
  let F := gargs[gargs.size - 2]!
  let .lam xn xty S _ := F | throwError "pair_force: the function is not a lambda{indentExpr F}"
  -- φ, from the summand with `‖P i - P j‖ ^ 2` abstracted.
  let φ ← withLocalDecl xn .default xty fun x => do
    let S := S.instantiate1 x
    let some outer := (if S.isAppOfArity ``Finset.sum 5 then some (S.getArg! 4) else none)
      | throwError "pair_force: not a sum{indentExpr S}"
    let .lam inm ity ibody _ := outer | throwError "pair_force: not a sum over i"
    withLocalDecl inm .default ity fun i => do
      let inner := ibody.instantiate1 i
      unless inner.isAppOfArity ``Finset.sum 5 do throwError "pair_force: not a sum over j"
      let .lam jnm jty jbody _ := inner.getArg! 4 | throwError "pair_force: not a sum over j"
      withLocalDecl jnm .default jty fun j => do
        let B := jbody.instantiate1 j
        let some pat := pairDistSq? i j B
          | throwError "pair_force: no ‖P i - P j‖ ^ 2 in{indentExpr B}"
        let B' ← kabstract B pat
        withLocalDecl `t .default (mkConst ``Real) fun t => do
          let body := B'.instantiate1 t
          if body.containsFVar x.fvarId! then
            throwError "pair_force: the summand depends on the points other than through{indentExpr pat}"
          mkLambdaFVars #[i, j, t] body
  let finN := (← inferType φ).bindingDomain!
  let c ← Term.elabTermEnsuringType stx[3] (← mkArrow finN (← mkArrow finN (← mkArrow (mkConst ``Real) (mkConst ``Real))))
  Term.synthesizeSyntheticMVarsNoPostponing
  let c ← instantiateMVars c
  -- The lemma, with `pos` found by unification and `c` evaluated at each pair's squared distance.
  let thm ← mkConstWithFreshMVarLevels ``neg_grad_pair_sum
  let (mvs, _, ty) ← forallMetaTelescopeReducing (← inferType thm)
  -- Arguments: N d φ c pos h.
  mvs[2]!.mvarId!.assign φ
  let lhsT := ty.getArg! 1
  unless ← isDefEq lhsT ng do throwError "pair_force: the term does not match neg_grad_pair_sum{indentExpr ng}"
  let pos ← instantiateMVars mvs[4]!
  -- The point of each pair's derivative, read off the hypothesis so it matches syntactically.
  let hTy ← instantiateMVars (← inferType mvs[5]!)
  let cPair ← forallTelescope hTy fun ijh hasD => do
    let x := hasD.getAppArgs.back!
    mkLambdaFVars #[ijh[0]!, ijh[1]!] (mkApp3 c ijh[0]! ijh[1]! x).headBeta
  unless ← isDefEq mvs[3]! cPair do throwError "pair_force: cannot assign the coefficient"
  -- The derivative hypothesis, at top level.
  let hGoal := mvs[5]!.mvarId!
  let hdI : Ident := ⟨hd⟩
  let rest ← Tactic.run hGoal do
    evalTactic (← `(tactic| intro i j hij))
    evalTactic (← `(tactic| beta_reduce))
    -- `ht : t ≠ 0` for the pair's point `t`, stated with the goal's own `t` so `field_simp` sees it.
    withMainContext do
      let g ← getMainGoal
      let t := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta.getAppArgs.back!
      let htTy ← mkAppM ``Ne #[t, ← mkNumeral (mkConst ``Real) 0]
      let pf ← Term.elabTermEnsuringType (← `(pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
        ($hdI _ _ ‹_›))))) htTy
      Term.synthesizeSyntheticMVarsNoPostponing
      let pf ← instantiateMVars pf
      -- Generalize `t` to a variable, so occurrences that differ only in instances become equal.
      let g ← g.assert `ht htTy pf
      let (_, g) ← g.generalize #[{ expr := t, xName? := `t }]
      let (_, g) ← g.intro1P
      replaceMainGoal [g]
    evalTactic (← `(tactic| grad_symbolic))
    evalTactic (← `(tactic| all_goals first | assumption | (field_simp; ring)))
  unless rest.isEmpty do throwError "pair_force: the derivative hypothesis was not proven"
  let pf ← instantiateMVars (mkAppN thm mvs)
  let rhs ← instantiateMVars (ty.getArg! 2)
  let pf ← mkExpectedTypeHint pf (← mkEq ng rhs)
  let motive ← kabstract lhs ng
  let motiveFn := Expr.lam `z (← inferType ng) motive .default
  let lhs' := motive.instantiate1 rhs
  Conv.updateLhs lhs' (← mkCongrArg motiveFn pf)

end Plato
