import Plato.Buffer
import Plato.Loop

/-!
`fn_to_mem`: the conv tactic that moves a function from `PackedArray`s to their buffers. Each
read `x.get k` becomes `x.1.read α (s * k)` and each write `x.set k y` becomes
`x.1.write (s * k) y`, where `s` is the byte size of `α` as a literal; each `let` and loop state
of a `PackedArray` type becomes its `ByteArray`, and a `PackedArray` result is read back from its
buffer with `PackedArray.ofBuf`. Exact: reads, writes and `let`s are equal by definition, and each
loop by `Loop.range_map` with `Subtype.val`. The lowering theorem proves the accesses in bounds.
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

/-- `fun b => B[x.1 := b]` for a variable `x` of a `PackedArray` type, failing if `B` uses `x`
other than through its buffer. -/
def abstractBuf (x B : Expr) : MetaM Expr := do
  let xb ← bufOf x
  withLocalDecl ((← x.fvarId!.getUserName).appendAfter "b") .default (← inferType xb) fun b => do
    let B' := B.replace fun t => if t == xb then some b else none
    if B'.containsFVar x.fvarId! then
      throwError "fn_to_mem: {x} is used other than through its buffer in{indentExpr B}"
    mkLambdaFVars #[b] B'

/-- The buffer form `T` of a `PackedArray` term `e`, with a proof of `e.1 = T`. A variable `x`
is `x.1`; a `let` or loop state of a `PackedArray` type is bound as its buffer, which is `x.1`
of the old variable. -/
partial def memArr (e : Expr) : TacticM (Expr × Expr) := do
  let hint (T pf : Expr) : MetaM (Expr × Expr) := do
    return (T, ← mkExpectedTypeHint pf (← mkEq (← bufOf e) T))
  match e with
  | .fvar _ => hint (← bufOf e) (← mkEqRefl (← bufOf e))
  | .letE n ty v b _ =>
    if ← isPackedArray ty then
      let (Tv, pv) ← memArr v
      withLocalDecl n .default ty fun s => do
        let (B, pb) ← memArr (b.instantiate1 s)
        let Bfun ← abstractBuf s B
        let .lam bn bty Bbody _ := Bfun | unreachable!
        let T := Expr.letE bn bty Tv Bbody false
        -- (let s := v; b).1 = (b v).1 = B[v.1] = B[Tv] = (let sb := Tv; B[sb])
        let p1 := mkApp (← mkLambdaFVars #[s] pb) v
        let p2 ← mkCongrArg Bfun pv
        hint T (← mkEqTrans p1 p2)
    else
      let v' ← memVal v
      withLocalDecl n .default ty fun x => do
        let (B, pb) ← memArr (b.instantiate1 x)
        hint (.letE n ty v' (B.abstract #[x]) false) (mkApp (← mkLambdaFVars #[x] pb) v)
  | _ =>
    if e.isAppOfArity ``PackedArray.set 6 then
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
        let body' ← mkLambdaFVars #[i] (← abstractBuf t B)
        let le ← mkAppM ``LE.le #[lo, i]
        let lt ← mkAppM ``LT.lt #[i, hi]
        let h ← withLocalDecl `h₁ .default le fun h₁ => withLocalDecl `h₂ .default lt fun h₂ => do
          mkLambdaFVars #[i, t, h₁, h₂] (← mkEqSymm pB)
        return (body', h)
      let bufTy ← inferType Ti
      let g ← withLocalDecl `x .default S fun x => do mkLambdaFVars #[x] (← bufOf x)
      -- range lo hi init.1 body' = (range lo hi init body).1
      let pmap ← mkAppOptM ``Loop.range_map #[bufTy, S, g, lo, hi, init, body', body, h]
      let T ← mkAppOptM ``Loop.range #[bufTy, lo, hi, Ti, body']
      let pre ← mkCongrArg (← withLocalDecl `a .default bufTy fun a => do
        mkLambdaFVars #[a] (← mkAppOptM ``Loop.range #[bufTy, lo, hi, a, body'])) pinit
      hint T (← mkEqTrans (← mkEqSymm pmap) pre)
    else
      throwError "fn_to_mem: cannot move to memory{indentExpr e}"

/-- `fn_to_mem` (conv): rewrites each read and write of a packed array to its buffer, binds
`PackedArray` `let`s and loop states as buffers, and reads a `PackedArray` result back with
`PackedArray.ofBuf`. Exact. -/
elab "fn_to_mem" : conv => withMainContext do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let ty ← inferType lhs
  if ← isPackedArray ty then
    let #[α, inst, n] := (← whnfR ty).getAppArgs | throwError "fn_to_mem: not a packed array type"
    let (T, pf) ← memArr lhs
    let e' ← mkAppOptM ``PackedArray.ofBuf #[α, inst, n, T]
    -- lhs = ofBuf n lhs.1 = ofBuf n T
    let p1 ← mkEqSymm (← mkAppOptM ``PackedArray.ofBuf_val #[α, inst, n, lhs])
    let p2 ← mkCongrArg (← mkAppOptM ``PackedArray.ofBuf #[α, inst, n]) pf
    Conv.updateLhs e' (← mkEqTrans p1 p2)
  else
    Conv.changeLhs (← memVal lhs)

end Plato
