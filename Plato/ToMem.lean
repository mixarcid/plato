import Plato.Buffer
import Plato.Loop

/-!
`fn_to_mem`: the conv tactic that moves a function from `PackedArray`s to their buffers. Each
read `x.get k` becomes `x.1.read α (s * k)` and each write `x.set k y` becomes
`x.1.write (s * k) y`, where `s` is the byte size of `α` as a literal; each `let` and loop state
whose type holds a `PackedArray` (a packed array, or a tuple with one inside) becomes its memory
form, with each array replaced by its buffer, and a `PackedArray` result is read back from its
buffer with `PackedArray.ofBuf`. Exact: reads, writes and `let`s are equal by definition, and each
loop by `Loop.range_map` with the map to the memory form. The lowering theorem proves the accesses in bounds.
See `fn_to_mem` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Tactic

/-- The byte size of `α` as a literal. -/
def storableSize (α inst : Expr) : MetaM Expr := do
  let some s := (← whnfD (mkApp2 (mkConst ``Storable.size) α inst)).rawNatLit?
    | throwError "fn_to_mem: the size of{indentExpr α}\nis not a literal"
  return mkNatLit s

/-- Whether `ty` is a `PackedArray` type. -/
def isPackedArray (ty : Expr) : MetaM Bool := return (← whnfR ty).isAppOf ``PackedArray

/-- `x.1` for a `PackedArray` `x`. -/
def bufOf (x : Expr) : MetaM Expr := do
  let .app (.app (.const ``Subtype [u]) β) p ← whnfD (← inferType x)
    | throwError "fn_to_mem: not a packed array{indentExpr x}"
  return mkApp3 (mkConst ``Subtype.val [u]) β p x

/-- Replaces each read `x.get k` in a term that is not a `PackedArray` by `x.1.read α (s * k)`.
Equal by definition. -/
def memVal (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    unless e.isAppOfArity ``PackedArray.get 5 do return .continue
    let #[α, inst, _, x, k] := e.getAppArgs | return .continue
    let off ← mkAppM ``HMul.hMul #[← storableSize α inst, k]
    return .done (mkApp4 (mkConst ``ByteArray.read) (← bufOf x) α inst off))

/-- Whether `ty` is a `PackedArray` type or a tuple with one inside. -/
partial def hasArr (ty : Expr) : MetaM Bool := do
  if ← isPackedArray ty then return true
  let ty ← whnfR ty
  if ty.isAppOfArity ``Prod 2 then return (← hasArr (ty.getArg! 0)) || (← hasArr (ty.getArg! 1))
  return false

/-- The memory form of a type: a `PackedArray` is its buffer, a tuple is taken componentwise. -/
partial def memTy (ty : Expr) : MetaM Expr := do
  if ← isPackedArray ty then return mkConst ``ByteArray
  let ty' ← whnfR ty
  if ty'.isAppOfArity ``Prod 2 then
    return mkApp2 (mkConst ``Prod [0, 0]) (← memTy (ty'.getArg! 0)) (← memTy (ty'.getArg! 1))
  return ty

/-- The memory form of a term `e`, by its type: `e.1` for a packed array, the tuple of the
components' memory forms for a tuple, and `e` otherwise. -/
partial def memOf (e : Expr) : MetaM Expr := do
  let ty ← inferType e
  if ← isPackedArray ty then return ← bufOf e
  if (← whnfR ty).isAppOfArity ``Prod 2 && (← hasArr ty) then
    return ← mkAppM ``Prod.mk #[← memOf (← mkAppM ``Prod.fst #[e]), ← memOf (← mkAppM ``Prod.snd #[e])]
  return e

/-- Rewrites each `Prod.fst` and `Prod.snd` in `e` with the type arguments read off its
argument's type, so that projections written with different but equal type arguments are equal
as terms. -/
def canonProj (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun t => do
    unless t.isAppOfArity ``Prod.fst 3 || t.isAppOfArity ``Prod.snd 3 do return .continue
    let x := t.appArg!
    let ty ← whnfR (← inferType x)
    unless ty.isAppOfArity ``Prod 2 do return .continue
    let .const c us := t.getAppFn | return .continue
    return .done (mkApp3 (.const c us) (ty.getArg! 0) (ty.getArg! 1) x))

/-- Pairs of the leaves of the memory form of `x` and the matching projections of `xb`. -/
partial def memLeaves (x xb : Expr) : MetaM (Array (Expr × Expr)) := do
  let ty ← inferType x
  if ← isPackedArray ty then return #[(← bufOf x, xb)]
  if (← whnfR ty).isAppOfArity ``Prod 2 && (← hasArr ty) then
    return (← memLeaves (← mkAppM ``Prod.fst #[x]) (← mkAppM ``Prod.fst #[xb])) ++
      (← memLeaves (← mkAppM ``Prod.snd #[x]) (← mkAppM ``Prod.snd #[xb]))
  return #[(x, xb)]

/-- `fun xb => B[memOf x := xb]` for a variable `x` whose type holds a packed array, failing if
`B` uses `x` other than through the leaves of its memory form. -/
def abstractMem (x B : Expr) : MetaM Expr := do
  let ty ← inferType x
  withLocalDecl ((← x.fvarId!.getUserName).appendAfter "b") .default (← memTy ty) fun xb => do
    let leaves ← (← memLeaves x xb).mapM fun (l, r) => return (← canonProj l, r)
    let B ← canonProj B
    let B' := B.replace fun t => leaves.findSome? fun (l, r) => if t == l then some r else none
    if B'.containsFVar x.fvarId! then
      throwError "fn_to_mem: {x} is used other than through its buffer in{indentExpr B}"
    mkLambdaFVars #[xb] B'

/-- The memory form `T` of a term `e` whose type holds a packed array, with a proof of
`memOf e = T`. A variable or projection is its memory form; a `let` or loop state whose type holds
a packed array is bound as its memory form. -/
partial def memArr (e : Expr) : TacticM (Expr × Expr) := do
  let hint (T pf : Expr) : MetaM (Expr × Expr) := do
    return (T, ← mkExpectedTypeHint pf (← mkEq (← memOf e) T))
  match e with
  | .fvar _ => hint (← memOf e) (← mkEqRefl (← memOf e))
  | .letE n ty v b _ =>
    if ← hasArr ty then
      let (Tv, pv) ← memArr v
      withLocalDecl n .default ty fun s => do
        let (B, pb) ← memArr (b.instantiate1 s)
        let Bfun ← abstractMem s B
        let .lam bn bty Bbody _ := Bfun | unreachable!
        let T := Expr.letE bn bty Tv Bbody false
        -- memOf (let s := v; b) = B[s := v] = Bfun (memOf v) = Bfun Tv = (let sb := Tv; B[sb])
        let p1 := mkApp (← mkLambdaFVars #[s] pb) v
        let p2 ← mkCongrArg Bfun pv
        hint T (← mkEqTrans p1 p2)
    else
      let v' ← memVal v
      withLocalDecl n .default ty fun x => do
        let (B, pb) ← memArr (b.instantiate1 x)
        hint (.letE n ty v' (B.abstract #[x]) false) (mkApp (← mkLambdaFVars #[x] pb) v)
  | .mdata _ b => memArr b
  | _ =>
    if (e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3) && !e.appArg!.isFVar &&
        (e.appArg!.isAppOf ``Loop.range || e.appArg!.isLet) then
      -- `memOf (x.1) = (memOf x).1` by definition, since `memOf` of a pair is a pair.
      let (Tx, px) ← memArr e.appArg!
      let pr ← withLocalDecl `a .default (← inferType Tx) fun a => do
        mkLambdaFVars #[a] (← mkAppM (if e.isAppOfArity ``Prod.fst 3 then ``Prod.fst else ``Prod.snd) #[a])
      hint (pr.beta #[Tx]) (← mkCongrArg pr px)
    else if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
      hint (← memOf e) (← mkEqRefl (← memOf e))
    else if e.isAppOfArity ``Prod.mk 4 then
      let a := e.getArg! 2
      let b := e.getArg! 3
      let (Ta, pa) ← if ← hasArr (← inferType a) then memArr a
        else do let a' ← memVal a; pure (a', ← mkEqRefl a')
      let (Tb, pb) ← if ← hasArr (← inferType b) then memArr b
        else do let b' ← memVal b; pure (b', ← mkEqRefl b')
      hint (← mkAppM ``Prod.mk #[Ta, Tb]) (← mkCongr (← mkCongrArg (mkApp2 (mkConst ``Prod.mk [0, 0]) (← inferType Ta) (← inferType Tb)) pa) pb)
    else if e.isAppOfArity ``PackedArray.set 6 then
      let #[α, inst, _, x, k, y] := e.getAppArgs | unreachable!
      let (Tx, px) ← memArr x
      let off ← mkAppM ``HMul.hMul #[← storableSize α inst, k]
      let y' ← memVal y
      let wr ← withLocalDecl `z .default (mkConst ``ByteArray) fun z => do
        mkLambdaFVars #[z] (mkApp5 (mkConst ``ByteArray.write) α inst z off y')
      hint (wr.beta #[Tx]) (← mkCongrArg wr px)
    else if e.isAppOfArity ``PackedArray.zero 3 then
      let #[α, inst, n] := e.getAppArgs | unreachable!
      let T := mkApp (mkConst ``ByteArray.zeros) (← mkAppM ``HMul.hMul #[← storableSize α inst, n])
      hint T (← mkEqRefl T)
    else if e.isAppOfArity ``Loop.range 5 then
      let #[S, lo, hi, init, body] := e.getAppArgs | unreachable!
      let .lam ni ti (.lam na _ _ _) _ := body
        | throwError "fn_to_mem: a loop body is not a function of the index and the state"
      let (Ti, pinit) ← memArr init
      let (body', h) ← withLocalDecl ni .default ti fun i => withLocalDecl na .default S fun t => do
        let (B, pB) ← memArr (body.beta #[i, t])
        let body' ← mkLambdaFVars #[i] (← abstractMem t B)
        let le ← mkAppM ``LE.le #[lo, i]
        let lt ← mkAppM ``LT.lt #[i, hi]
        let h ← withLocalDecl `h₁ .default le fun h₁ => withLocalDecl `h₂ .default lt fun h₂ => do
          mkLambdaFVars #[i, t, h₁, h₂] (← mkEqSymm pB)
        return (body', h)
      let memS ← memTy S
      let g ← withLocalDecl `x .default S fun x => do mkLambdaFVars #[x] (← memOf x)
      -- range lo hi (memOf init) body' = memOf (range lo hi init body)
      let pmap ← mkAppOptM ``Loop.range_map #[memS, S, g, lo, hi, init, body', body, h]
      let T ← mkAppOptM ``Loop.range #[memS, lo, hi, Ti, body']
      let pre ← mkCongrArg (← withLocalDecl `a .default memS fun a => do
        mkLambdaFVars #[a] (← mkAppOptM ``Loop.range #[memS, lo, hi, a, body'])) pinit
      hint T (← mkEqTrans (← mkEqSymm pmap) pre)
    else
      throwError "fn_to_mem: cannot move to memory{indentExpr e}"

/-- Replaces each tuple `(x.1, x.2)` in `e` by `x`, innermost first. Equal by the eta rule for
pairs. -/
def etaTuples (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun t => do
    unless t.isAppOfArity ``Prod.mk 4 do return .continue
    let a := t.getArg! 2
    let b := t.getArg! 3
    if a.isAppOfArity ``Prod.fst 3 && b.isAppOfArity ``Prod.snd 3 && a.appArg! == b.appArg! then
      return .done a.appArg!
    return .continue)

/-- The value of type `ty` whose memory form is `m`: arrays are read back with
`PackedArray.ofBuf`, tuples componentwise. -/
partial def unMem (ty m : Expr) : MetaM Expr := do
  if ← isPackedArray ty then
    let #[α, inst, n] := (← whnfR ty).getAppArgs | throwError "fn_to_mem: not a packed array type"
    return ← mkAppOptM ``PackedArray.ofBuf #[α, inst, n, m]
  let ty' ← whnfR ty
  if ty'.isAppOfArity ``Prod 2 && (← hasArr ty) then
    return ← mkAppM ``Prod.mk #[← unMem (ty'.getArg! 0) (← mkAppM ``Prod.fst #[m]),
      ← unMem (ty'.getArg! 1) (← mkAppM ``Prod.snd #[m])]
  return m

/-- A proof of `unMem ty (memOf e) = e`, by `PackedArray.ofBuf_val` at each array and the eta rule
for pairs. -/
partial def unMemOf (e : Expr) : MetaM Expr := do
  let ty ← inferType e
  if ← isPackedArray ty then
    let #[α, inst, n] := (← whnfR ty).getAppArgs | throwError "fn_to_mem: not a packed array type"
    return ← mkAppOptM ``PackedArray.ofBuf_val #[α, inst, n, e]
  let ty' ← whnfR ty
  if ty'.isAppOfArity ``Prod 2 && (← hasArr ty) then
    let pa ← unMemOf (← mkAppM ``Prod.fst #[e])
    let pb ← unMemOf (← mkAppM ``Prod.snd #[e])
    let pf ← mkCongr (← mkCongrArg (mkApp2 (mkConst ``Prod.mk [0, 0]) (ty'.getArg! 0) (ty'.getArg! 1)) pa) pb
    return ← mkExpectedTypeHint pf (← mkEq (← unMem ty (← memOf e)) e)
  mkEqRefl e

/-- `fn_to_mem` (conv): rewrites each read and write of a packed array to its buffer, binds
`PackedArray` `let`s and loop states as buffers, and reads a `PackedArray` result, or each array in a tuple
result, back with `PackedArray.ofBuf`. Tuples `(x.1, x.2)` left by the rewriting become `x`.
Exact. -/
elab "fn_to_mem" : conv => withMainContext do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let ty ← inferType lhs
  if ← isPackedArray ty then
    let #[α, inst, n] := (← whnfR ty).getAppArgs | throwError "fn_to_mem: not a packed array type"
    let (T, pf) ← memArr lhs
    let T ← etaTuples T
    let e' ← mkAppOptM ``PackedArray.ofBuf #[α, inst, n, T]
    -- lhs = ofBuf n lhs.1 = ofBuf n T
    let p1 ← mkEqSymm (← mkAppOptM ``PackedArray.ofBuf_val #[α, inst, n, lhs])
    let p2 ← mkCongrArg (← mkAppOptM ``PackedArray.ofBuf #[α, inst, n]) pf
    Conv.updateLhs e' (← mkEqTrans p1 p2)
  else if ← hasArr ty then
    let (T, pf) ← memArr lhs
    let r ← withLocalDecl `m .default (← memTy ty) fun m => do
      mkLambdaFVars #[m] (← unMem ty m)
    -- lhs = unMem (memOf lhs) = unMem T
    let p1 ← mkEqSymm (← unMemOf lhs)
    let p2 ← mkCongrArg r pf
    -- The memory form is computed once, by a `let`.
    let e' ← etaTuples (.letE `m (← memTy ty) T r.bindingBody! false)
    Conv.updateLhs e' (← mkExpectedTypeHint (← mkEqTrans p1 p2) (← mkEq lhs e'))
  else
    Conv.changeLhs (← memVal lhs)

end Plato
