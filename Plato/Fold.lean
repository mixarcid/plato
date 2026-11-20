import Plato.Session
import Plato.Loop
import Plato.Buffer

/-!
The float fold, `plato_fold NAME := PREV` (stage 8c of the trace): after rounding, every rounded
real operation on float values is folded into the float operation, and every `let` becomes a
float. The result type changes from ℝ to `F64`, so the stage's view reads the result as a real.
Also `const_exact`, which turns an exactly representable real literal into a float constant.
See `real_to_float` and `const_exact` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Tactic Command Simp

/-- `const_exact`: a natural-number real literal `n < 2^53`, including a general `0` or `1`, becomes `c.toReal` for the Float64
constant `c` with value `n`. Exact; the proof is `Flt.toReal_eq_nat` with side conditions by `decide`. -/
simproc_decl constExact ((OfNat.ofNat _ : ℝ)) := fun e => do
  let some n := e.nat? <|> (if e.isAppOfArity ``OfNat.ofNat 3 then e.getArg! 1 |>.rawNatLit? else none)
    | return .continue
  unless n < 2 ^ 53 do return .continue
  let bits := (Float.ofNat n).toBits
  let c := mkApp (mkConst ``F64.ofUInt64) (toExpr bits)
  let x := F64.ofUInt64 bits
  let some (false, M, E) := x.decode | return .continue
  let k : Nat := (-E).toNat
  -- The three side conditions, with their types taken from the lemma, each proven by `decide`.
  let thm ← mkAppOptM ``Flt.toReal_eq_nat
    #[mkNatLit 11, mkNatLit 52, c, toExpr M, toExpr n, toExpr k, toExpr E]
  let hyps ← forallTelescope (← inferType thm) fun hs _ => hs.mapM fun h => do
    instantiateMVars (← inferType h)
  let pf := mkAppN thm (← hyps.mapM fun h => (mkDecideProof h : MetaM Expr))
  -- `pf : c.toReal = ↑n`; simp needs `e = c.toReal`, and `↑n` is `e` up to the cast lemmas
  -- (and the instance, which may come from a general `0` such as an additive monoid's).
  let castEq ← match n with
    | 0 => mkAppOptM ``Nat.cast_zero #[mkConst ``Real, none]
    | 1 => mkAppOptM ``Nat.cast_one #[mkConst ``Real, none]
    | _ => mkAppOptM ``Nat.cast_ofNat #[mkConst ``Real, toExpr n, none, none]
  let castEq ← mkExpectedTypeHint castEq
    (← mkEq (← mkAppOptM ``Nat.cast #[mkConst ``Real, none, toExpr n]) e)
  let pf ← mkEqSymm (← mkEqTrans pf castEq)
  return .done { expr := ← mkAppM ``Flt.toReal #[c], proof? := pf }

/-- The fold stage's conv tactic, applied to each let value and to the body. An update of a flat
state's view at `k` becomes a `set`, with `k < n` discharged by `omega` from the loop bounds and
the index `let`s in scope. -/
def foldTactic : MetaM Syntax :=
  `(conv| simp (disch := omega) only [Flt.rnd_add_toReal, Flt.rnd_sub_toReal, Flt.rnd_mul_toReal,
      Flt.rnd_div_toReal, constExact, Plato.PackedArray.toReals_apply, Plato.PackedArray.update_toReals])

/-- The float value viewed by `v`: `F` for `F.toReal` or `F.toReals`. -/
def asView? (v : Expr) : Option Expr :=
  if v.isAppOfArity ``Flt.toReal 3 then some v.appArg!
  else if v.isAppOfArity ``Plato.PackedArray.toReals 5 then some v.appArg!
  else none

/-- The view of a float value: `F.toReal` for a float, `F.toReals` for an array of floats. -/
def viewOf (F : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType F)
  if ty.isAppOf ``Plato.PackedArray then mkAppM ``Plato.PackedArray.toReals #[F] else mkAppM ``Flt.toReal #[F]

/-- Whether a type is viewed by the fold: ℝ, or `ℕ → ℝ` (a flat state). -/
def isViewed (ty : Expr) : MetaM Bool := do
  if ← isDefEq ty (mkConst ``Real) then return true
  isDefEq ty (← mkArrow (mkConst ``Nat) (mkConst ``Real))

/-- Folds a term. For a body, returns the float term `F` and a proof of `e = view F`, where the
view is `F.toReal` or, for a flat state `ℕ → ℝ`, `F.toReals`. For `fun x => b`, returns
`fun x => F` and a proof that `e = fun x => view F`. For a viewed `let x := v; b`, folds `v`,
binds a float `x' := F`, and continues with `view x'` in place of `x`; a `let` of another type,
such as an index, is kept, with its equation in scope for `omega`. For a loop
`Loop.range lo hi init body` with a viewed state, folds `init` (the zero flat state is the zero
array of `size` elements) and the body with its state viewed and the loop bounds in scope, and
joins them with `Loop.range_map`. -/
partial def foldTele (tac : Syntax) (size : Option Syntax) (e : Expr) : TacticM (Expr × Expr) := do
  let fold (v : Expr) : TacticM (Expr × Expr) := do
    let (v', pv) ← match ← convPart tac v with
      | some r => pure r
      | none => pure (v, ← mkEqRefl v)
    let some F := asView? v'
      | throwError "plato_fold: this does not fold to a float:{indentExpr v'}"
    return (F, pv)
  match e with
  | .lam n ty b bi =>
    withLocalDecl n bi ty fun x => do
      let (b', pb) ← foldTele tac size (b.instantiate1 x)
      return (← mkLambdaFVars #[x] b', ← mkFunExt (← mkLambdaFVars #[x] pb))
  | .letE n ty v b _ =>
    unless ← isViewed ty do
      -- A let of another type, such as an index: kept, with the body folded under it and the
      -- equation `x = v` in scope, so `omega` can bound array indices.
      return ← withLocalDecl n .default ty fun x => do
        let hTy ← mkEq x v
        withLocalDecl (n.appendAfter "_eq") .default hTy fun hx => do
          let (B, pb) ← foldTele tac size (b.instantiate1 x)
          let e' := Expr.letE n ty v (B.abstract #[x]) false
          let pf := mkApp2 (← mkLambdaFVars #[x, hx] pb) v (← mkEqRefl v)
          return (e', ← mkExpectedTypeHint pf (← mkEq e (← viewOf e')))
    let (F, pv) ← fold v
    withLocalDecl n .default (← inferType F) fun x' => do
      let (B, pb) ← foldTele tac size (b.instantiate1 (← viewOf x'))
      let e' := Expr.letE n (← inferType F) F (B.abstract #[x']) false
      -- (let x := v; b) = (fun x => b) (view F) = (fun x' => b[view x']) F = view (let x' := F; B)
      let p1 ← mkCongrArg (.lam n ty b .default) pv
      let p2 ← mkCongrFun (← mkFunExt (← mkLambdaFVars #[x'] pb)) F
      let pf ← mkEqTrans p1 p2
      return (e', ← mkExpectedTypeHint pf (← mkEq e (← viewOf e')))
  | _ =>
    if e.isAppOfArity ``Loop.range 5 then
      let #[S, lo, hi, init, body] := e.getAppArgs | unreachable!
      let .lam ni ti (.lam na _ _ _) _ := body
        | throwError "plato_fold: a loop body is not a function of the index and the state"
      let (A, pinit) ← do
        if (← whnfR S).isForall && init.isAppOfArity ``OfNat.ofNat 3 then
          let some size := size
            | throwError "plato_fold: a flat state needs the array size: `plato_fold … size n`"
          let n ← Term.elabTermEnsuringType size (mkConst ``Nat)
          Term.synthesizeSyntheticMVarsNoPostponing
          let n ← instantiateMVars n
          let pz ← mkAppM ``Plato.PackedArray.toReals_zero #[n]
          let A ← mkAppOptM ``Plato.PackedArray.zero #[mkConst ``F64, none, n]
          pure (A, ← mkExpectedTypeHint (← mkEqSymm pz) (← mkEq init (← viewOf A)))
        else fold init
      let fTy ← inferType A
      let (body', h) ← withLocalDecl ni .default ti fun i => withLocalDecl na .default fTy fun x => do
        let le ← mkAppM ``LE.le #[lo, i]
        let lt ← mkAppM ``LT.lt #[i, hi]
        withLocalDecl `h₁ .default le fun h₁ => withLocalDecl `h₂ .default lt fun h₂ => do
          let (B, pb) ← foldTele tac size (body.beta #[i, ← viewOf x])
          return (← mkLambdaFVars #[i, x] B, ← mkLambdaFVars #[i, x, h₁, h₂] pb)
      let g ← withLocalDecl `y .default fTy fun y => do mkLambdaFVars #[y] (← viewOf y)
      let pmap ← mkAppOptM ``Loop.range_map #[S, fTy, g, lo, hi, A, body, body', h]
      let pre ← mkCongrArg (← withLocalDecl `a .default S fun a => do
        mkLambdaFVars #[a] (← mkAppOptM ``Loop.range #[S, lo, hi, a, body])) pinit
      let F ← mkAppOptM ``Loop.range #[fTy, lo, hi, A, body']
      return (F, ← mkExpectedTypeHint (← mkEqTrans pre pmap) (← mkEq e (← viewOf F)))
    fold e

/-- `plato_fold NAME := PREV` folds rounded real arithmetic on floats into float arithmetic.
`NAME` returns a float, or an array of floats for a flat state, whose size `n` is given by
`size n` in terms of the arguments; `NAME.eq` proves `PREV = fun xs => view (NAME xs)`. -/
syntax (name := platoFold) (docComment)? "plato_fold " ident " := " ident (" size " term)? : command

@[command_elab platoFold]
def elabPlatoFold : CommandElab := fun stx => do
  let name := stx[2].getId
  let prev := stx[4].getId
  liftTermElabM do
    let info ← getConstInfoDefn prev
    let tac ← foldTactic
    let goal ← mkFreshExprMVar (mkConst ``True)
    let result ← IO.mkRef (none : Option (Expr × Expr))
    discard <| Tactic.run goal.mvarId! do
      let sizeStx := if stx[5].getNumArgs > 0 then some stx[5][1] else none
      result.set (some (← foldTele tac sizeStx info.value))
      closeMainGoal `plato (mkConst ``True.intro)
    let some (val, pf) ← result.get | throwError "plato_fold: no result"
    let ty ← inferType val
    addStageDef name ty val
    addStageDoc name stx[0]
    -- The view of the fold alone: `fun g xs => view (g xs)`.
    let inner ← withLocalDecl `g .default ty fun g => lambdaTelescope val fun xs _ => do
      mkLambdaFVars #[g] (← mkLambdaFVars xs (← viewOf (mkAppN g xs)))
    let eqTy ← mkEq (mkConst prev) (inner.beta #[mkConst name])
    addStageThm (name ++ `eq) eqTy (← mkExpectedTypeHint pf eqTy)
    let prevView := mkConst (prev ++ `view)
    let view ← withLocalDecl `g .default ty fun g => do
      mkLambdaFVars #[g] (mkApp prevView (inner.beta #[g]))
    addStageDef (name ++ `view) (← mkArrow ty (← inferType prevView).bindingBody!) view
    let certTy ← mkAppM ``Cert #[← certStart prev, mkApp (mkConst (name ++ `view)) (mkConst name)]
    let step ← mkAppM ``Cert.exact #[← mkCongrArg prevView (mkConst (name ++ `eq))]
    let cert ← mkAppM ``Cert.trans #[mkConst (prev ++ `cert), step]
    addStageDef (name ++ `cert) certTy (← mkExpectedTypeHint cert certTy)

end Plato
