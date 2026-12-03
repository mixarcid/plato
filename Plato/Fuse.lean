import Plato.Loop

/-!
Loop fusion and the let rearrangements around it: the conv tactics `float_lets`, which moves a
`let` out of a pair, `loop_fuse`, which joins two independent loops over the same indices into
one loop over the pair of their states, `cse_lets`, which replaces a recomputed value by the
`let` in scope that already holds it, and `bind_loops`, which gives each nested loop a `let`. See `loop_fuse` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Tactic

/-- Runs `post` at every subterm of the conv goal, innermost first, through simp's traversal,
which supplies the congruence proofs; `let`s are kept. -/
def convPost (name : String) (post : Expr → MetaM (Option (Expr × Option Expr))) : TacticM Unit := do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let cfg : Simp.Config := { zeta := false, zetaDelta := false, proj := false, eta := false, iota := false }
  let ctx ← Simp.mkContext cfg (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let methods : Simp.Methods := { post := fun e => do
    match ← post e with
    | some (e', pf) => return .visit { expr := e', proof? := pf }
    | none => return .continue }
  let (r, _) ← Simp.main lhs ctx (methods := methods)
  if r.expr == lhs then throwError "{name}: nothing to do"
  Conv.updateLhs r.expr (← r.getProof)

/-- `float_lets` moves a `let` out of either component of a pair, out of a projection and out of
another `let`'s value: `(let x := v; a, b)` becomes `let x := v; (a, b)`, `(let x := v; a).1`
becomes `let x := v; a.1`, and `let y := (let x := v; a); b` becomes `let x := v; let y := a; b`.
Exact, by definition. -/
syntax (name := floatLets) "float_lets" : conv

/-- One step of `float_lets` at the root of `e`, if one applies. -/
def floatLetStep (e : Expr) : Option Expr :=
  if let .letE m tm (.letE n ty v a nd') b nd := e then
    some (.letE n ty v (.letE m (tm.liftLooseBVars 0 1) a (b.liftLooseBVars 1 1) nd) nd')
  else if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    match e.appArg! with
    | .letE n ty v a nd => some (.letE n ty v (mkApp (e.appFn!.liftLooseBVars 0 1) a) nd)
    | _ => none
  else if e.isAppOfArity ``Prod.mk 4 then
    let args := e.getAppArgs
    let (α, β, a, b) := (args[0]!, args[1]!, args[2]!, args[3]!)
    match a, b with
    | .letE n ty v body nd, _ =>
      some (.letE n ty v (mkAppN e.getAppFn #[α, β, body, b.liftLooseBVars 0 1]) nd)
    | _, .letE n ty v body nd =>
      some (.letE n ty v (mkAppN e.getAppFn #[α, β, a.liftLooseBVars 0 1, body]) nd)
    | _, _ => none
  else none

/-- `float_lets` everywhere in `e`, innermost first, until no step applies. -/
partial def floatLetsIn (e : Expr) : Expr :=
  let e := match e with
    | .app f a => .app (floatLetsIn f) (floatLetsIn a)
    | .lam n t b bi => .lam n t (floatLetsIn b) bi
    | .letE n t v b nd => .letE n t (floatLetsIn v) (floatLetsIn b) nd
    | .mdata d b => .mdata d (floatLetsIn b)
    | e => e
  match floatLetStep e with
  | some e' => floatLetsIn e'
  | none => e

@[tactic floatLets]
def evalFloatLets : Tactic := fun _ => do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let lhs' := floatLetsIn lhs
  if lhs' == lhs then throwError "float_lets: nothing to do"
  Conv.changeLhs lhs'

/-- The loops `Loop.range lo hi a f` in `t` that use no variable bound inside `t`, in pre-order,
without entering a loop already collected. -/
partial def closedLoops (t : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if t.isAppOfArity ``Loop.range 5 && !t.hasLooseBVars then acc.push t else
  match t with
  | .app f a => closedLoops a (closedLoops f acc)
  | .lam _ ty b _ | .forallE _ ty b _ => closedLoops b (closedLoops ty acc)
  | .letE _ ty v b _ => closedLoops b (closedLoops v (closedLoops ty acc))
  | .mdata _ b | .proj _ _ b => closedLoops b acc
  | _ => acc

/-- `loop_fuse` joins two loops `range lo hi a f` and `range lo hi b g` with the same bounds,
found in the smallest subterm that contains both and with neither using a variable bound inside
it, into `let w := range lo hi (a, b) (fun i p => (f i p.1, g i p.2))`, with `w.1` and `w.2` in
their places. Exact, by `Loop.range_pair`. -/
syntax (name := loopFuse) "loop_fuse" : conv

/-- Fuses the first two loops of `e` with the same bounds that use no variable bound inside
`e`, looking through `e`'s leading `let`s. Returns the new term and a proof of `e = e'`. -/
partial def fuseIn (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let loops := closedLoops e
  let mut pair := none
  for i in [:loops.size] do
    for j in [i+1:loops.size] do
      let (l₁, l₂) := (loops[i]!, loops[j]!)
      if pair.isNone && l₁ != l₂ && l₁.getArg! 1 == l₂.getArg! 1 && l₁.getArg! 2 == l₂.getArg! 2 then
        pair := some (l₁, l₂)
  match pair with
  | some (r₁, r₂) =>
    let #[S, lo, hi, a, f] := r₁.getAppArgs | return none
    let #[T, _, _, b, g] := r₂.getAppArgs | return none
    let pf ← mkAppOptM ``Loop.range_pair #[S, T, lo, hi, a, b, f, g]
    let some (_, _, W) := (← inferType pf).eq? | return none
    let W ← Core.betaReduce W
    let wTy ← inferType W
    -- `e` as a function of the pair.
    let C ← withLocalDecl `w .default wTy fun w => do
      let w₁ ← mkAppM ``Prod.fst #[w]
      let w₂ ← mkAppM ``Prod.snd #[w]
      let body := e.replace fun t => if t == r₁ then some w₁ else if t == r₂ then some w₂ else none
      mkLambdaFVars #[w] body
    let e' := Expr.letE `w wTy W C.bindingBody! false
    return some (e', ← mkExpectedTypeHint (← mkCongrArg C pf) (← mkEq e e'))
  | none =>
    -- Look under the leading `let`; the proof under it is a `let` too, equal by zeta.
    let .letE n ty v b _ := e | return none
    withLetDecl n ty v fun x => do
      let some (b', pf) ← fuseIn (b.instantiate1 x) | return none
      let e' ← mkLetFVars #[x] b' (usedLetOnly := false)
      return some (e', ← mkExpectedTypeHint (← mkLetFVars #[x] pf (usedLetOnly := false)) (← mkEq e e'))

@[tactic loopFuse]
def evalLoopFuse : Tactic := fun _ => convPost "loop_fuse" fun e => do
  return (← fuseIn e).map fun (e', pf) => (e', some pf)

/-- `cse_lets` replaces each subterm whose value, with the `let`s in scope substituted, is that
of a `let` in scope by that `let`'s variable, the largest subterms first; values are compared
up to reducible unfolding. Exact, by definition. -/
syntax (name := cseLets) "cse_lets" : conv

/-- The work of `cse_lets` on `e`, with `env` the `let` variables in scope and their values with
the earlier `let`s substituted. -/
partial def cseIn (env : Array (Expr × Expr)) (e : Expr) : MetaM Expr := do
  let vars := env.map (·.1)
  let vals := env.map (·.2)
  let full (t : Expr) : Expr := t.replaceFVars vars vals
  let trivial (t : Expr) : Bool := t.isFVar || t.isConst || t.isLit || t.isBVar
  let rec go (t : Expr) : MetaM Expr := do
    if !t.hasLooseBVars && !trivial t then
      let ft := full t
      -- Syntactic first; then up to reducible unfolding, for implicit arguments written apart.
      if let some (x, _) := env.reverse.find? fun (x, v) => v == ft && t != x then
        return x
      for (x, v) in env.reverse do
        if v.getAppFn == ft.getAppFn && v.getAppNumArgs == ft.getAppNumArgs && t != x then
          if ← withReducible (isDefEq v ft) then return x
    match t with
    | .letE n ty v b nd =>
      let v' ← go v
      withLetDecl n ty v' fun x => do
        let b' ← cseIn (env.push (x, full v')) (b.instantiate1 x)
        let r ← mkLetFVars #[x] b' (usedLetOnly := false)
        -- Keep `have` as `have`.
        match r with
        | .letE n ty v b _ => return .letE n ty v b nd
        | r => return r
    | .lam n ty b bi =>
      withLocalDecl n bi ty fun x => do mkLambdaFVars #[x] (← cseIn env (b.instantiate1 x))
    | .app f a => return .app (← go f) (← go a)
    | .mdata d b => return .mdata d (← go b)
    | _ => return t
  go e

@[tactic cseLets]
def evalCseLets : Tactic := fun _ => do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let lhs' ← cseIn #[] lhs
  if lhs' == lhs then throwError "cse_lets: nothing to do"
  Conv.changeLhs lhs'

/-- The loop to bind first in `e`: a `Loop.rangeU64` or `Loop.range` subterm outside any `fun`,
other than `e` itself when `top`; of nested ones, the innermost. -/
partial def innerLoop (e : Expr) (top : Bool := true) : Option Expr :=
  let isLoop := e.isAppOfArity ``Loop.rangeU64 5 || e.isAppOfArity ``Loop.range 5
  if isLoop && !top then
    -- A loop in its bounds or initial state comes first.
    (e.getAppArgs.extract 1 4).findSome? (innerLoop · false) <|> some e
  else match e with
    | .app f a => innerLoop f false <|> innerLoop a false
    | .mdata _ b => innerLoop b top
    | _ => none

/-- `bind_loops` binds each loop that is part of a `let` value or of a region's final value,
rather than the whole of it, by a `let` just before, innermost first, also inside loop bodies:
`let x := f (range lo hi s g); b` becomes `let w := range lo hi s g; let x := f w; b`. Exact,
by definition. -/
syntax (name := bindLoops) "bind_loops" : conv

/-- The work of `bind_loops` on a region `e`: `let`s ending in a value. -/
partial def bindLoopsIn (e : Expr) : MetaM Expr := do
  let bind (L : Expr) (rest : Expr → Expr) : MetaM Expr := do
    withLetDecl `w (← inferType L) (← loopBodies L) fun w => do
      let e' ← bindLoopsIn (rest w)
      mkLetFVars #[w] e' (usedLetOnly := false)
  match e with
  | .letE n ty v b nd =>
    if let some L := innerLoop v then
      return ← bind L fun w => .letE n ty (v.replace fun t => if t == L then some w else none) b nd
    let v ← loopBodies v
    withLetDecl n ty v fun x => do
      let r ← mkLetFVars #[x] (← bindLoopsIn (b.instantiate1 x)) (usedLetOnly := false)
      match r with
      | .letE n ty v b _ => return .letE n ty v b nd
      | r => return r
  | .mdata _ b => bindLoopsIn b
  | _ =>
    if let some L := innerLoop e then
      return ← bind L fun w => e.replace fun t => if t == L then some w else none
    loopBodies e
where
  /-- `bind_loops` inside the body of `e` if it is a loop. -/
  loopBodies (e : Expr) : MetaM Expr := do
    unless e.isAppOfArity ``Loop.rangeU64 5 || e.isAppOfArity ``Loop.range 5 do return e
    let .lam ni ti (.lam ns ts body bs) bi := e.appArg! | return e
    let f ← withLocalDecl ni bi ti fun i => withLocalDecl ns bs (ts.instantiate1 i) fun st => do
      mkLambdaFVars #[i, st] (← bindLoopsIn (body.instantiateRev #[i, st]))
    return mkApp e.appFn! f

@[tactic bindLoops]
def evalBindLoops : Tactic := fun _ => do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let lhs' ← bindLoopsIn lhs
  if lhs' == lhs then throwError "bind_loops: nothing to do"
  Conv.changeLhs lhs'

end Plato
