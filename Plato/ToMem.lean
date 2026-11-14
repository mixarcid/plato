import Plato.Bounds
import Plato.Session
import Plato.Loop

/-!
`fn_to_mem`: the conv tactic that moves a function's array inputs into one memory buffer. Each
read `x.get k` of an `F64Array` input becomes `mem.readF64 (off + 8 * k)`, where
`mem := Mem.pack [x₀.1, x₁.1, …]` packs the inputs in order and `off` is where `x` starts. The
step is exact; each rewrite needs `k` below the array's length, which `discharge_bounds` proves
from the enclosing loops' bounds. See `fn_to_mem` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Tactic

/-- Element `k` of an array packed after the parts `l₁` is a read at `off + 8 * k`, where `off`
is the size of `l₁`. Needs `k < n`. -/
theorem F64Array.get_eq_readF64_pack {n : ℕ} (l₁ l₂ : List Mem) (x : F64Array n) (k off : ℕ)
    (hoff : (Mem.pack l₁).size = off) (h : k < n) :
    x.get k = (Mem.pack (l₁ ++ x.1 :: l₂)).readF64 (off + 8 * k) := by
  subst hoff
  simp only [Mem.pack, List.foldl_append, List.foldl_cons]
  rw [Mem.readF64_foldl_append l₂ (by rw [ByteArray.size_append, F64Array.size_val]; omega),
    Mem.readF64_append_right]
  rfl

/-- The first packed array: element `k` is a read at `8 * k`. Needs `k < n`. -/
theorem F64Array.get_eq_readF64_pack_first {n : ℕ} (l₂ : List Mem) (x : F64Array n) (k : ℕ)
    (h : k < n) : x.get k = (Mem.pack (x.1 :: l₂)).readF64 (8 * k) := by
  have := F64Array.get_eq_readF64_pack [] l₂ x k 0 rfl h
  rwa [Nat.zero_add] at this

/-- An array input of the function being moved to memory: the variable, its length, and where
it starts in the buffer (`none` for the first). -/
structure MemPart where
  x : Expr
  n : Expr
  off : Option Expr
  deriving Inhabited

/-- Proves `goal` by `discharge_bounds` in the current context, or fails naming the goal. -/
def proveBound (goal : Expr) : TacticM Expr := do
  let m ← mkFreshExprMVar goal
  let gs ← Tactic.run m.mvarId! (evalTactic (← `(tactic| discharge_bounds)))
  unless gs.isEmpty do throwError "fn_to_mem: could not prove{indentExpr goal}"
  instantiateMVars m

/-- The distinct `x.get k` subterms of `e`. -/
partial def getsOf (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``F64Array.get 3 then
    if acc.contains e then acc else acc.push e
  else match e with
    | .app f a => getsOf a (getsOf f acc)
    | .lam _ d b _ | .forallE _ d b _ => getsOf b (getsOf d acc)
    | .letE _ t v b _ => getsOf b (getsOf v (getsOf t acc))
    | .mdata _ b => getsOf b acc
    | _ => acc

/-- Rewrites each `x.get k` in a term without binders, proving each `k` in bounds. Returns the
new term and a proof of `e = e'`. -/
def memLeaf (parts : Array MemPart) (l : Array Expr) (e : Expr) : TacticM (Expr × Expr) := do
  let mut cur := e
  let mut pf ← mkEqRefl e
  let gets := getsOf e
  for g in gets do
    let #[_, x, k] := g.getAppArgs | unreachable!
    let some idx := parts.findIdx? (·.x == x) | continue
    let part : MemPart := parts[idx]!
    let hk ← proveBound (← mkAppM ``LT.lt #[k, part.n])
    let l₁ := l.toList.take idx
    let l₂ := l.toList.drop (idx + 1)
    let mkList (xs : List Expr) : MetaM Expr := mkListLit (mkConst ``Mem) xs
    let pg ← match part.off with
      | none => mkAppM ``F64Array.get_eq_readF64_pack_first #[← mkList l₂, x, k, hk]
      | some off =>
        let hoffTy ← mkEq (← mkAppM ``ByteArray.size #[← mkAppM ``Mem.pack #[← mkList l₁]]) off
        let hoff ← mkFreshExprMVar hoffTy
        let gs ← Tactic.run hoff.mvarId! (evalTactic (← `(tactic|
          simp only [Mem.pack, List.foldl_cons, List.foldl_nil, ByteArray.size_append,
            F64Array.size_val, ByteArray.size_empty, Nat.zero_add])))
        unless gs.isEmpty do throwError "fn_to_mem: could not compute the offset{indentExpr off}"
        mkAppM ``F64Array.get_eq_readF64_pack #[← mkList l₁, ← mkList l₂, x, k, off, hoff, hk]
    -- State the rewrite with the buffer written as `Mem.pack l`.
    let mem ← mkAppM ``Mem.pack #[← mkList l.toList]
    let k8 ← mkAppM ``HMul.hMul #[mkNatLit 8, k]
    let addr ← match part.off with
      | none => pure k8
      | some off => mkAppM ``HAdd.hAdd #[off, k8]
    let g' ← mkAppM ``Mem.readF64 #[mem, addr]
    let pg ← mkExpectedTypeHint pg (← mkEq g g')
    let motive ← withLocalDecl `y .default (← inferType g) fun y => do
      mkLambdaFVars #[y] (cur.replace fun t => if t == g then some y else none)
    pf ← mkEqTrans pf (← mkCongrArg motive pg)
    cur := motive.beta #[g']
  return (cur, pf)

/-- Walks `e` through `let`s and `Loop.range` bodies, with each `let` variable's value and each
loop index's bounds in context as hypotheses, and rewrites the reads in the leaves. Returns the
new term and a proof of `e = e'`. -/
partial def memTele (parts : Array MemPart) (l : Array Expr) (e : Expr) : TacticM (Expr × Expr) := do
  match e with
  | .letE n ty v b _ =>
    let (v', pv) ← memTele parts l v
    withLocalDecl n .default ty fun x => do
      let hxTy ← mkEq x v'
      withLocalDecl `hx .default hxTy fun hx => do
        let (B, pb) ← memTele parts l (b.instantiate1 x)
        let e' := Expr.letE n ty v' (B.abstract #[x]) false
        -- (let x := v; b) = (fun x => b) v' = B[v'] = (let x := v'; B)
        let p1 ← mkCongrArg (.lam n ty b .default) pv
        let p2 := mkApp2 (← mkLambdaFVars #[x, hx] pb) v' (← mkEqRefl v')
        return (e', ← mkExpectedTypeHint (← mkEqTrans p1 p2) (← mkEq e e'))
  | _ =>
    if e.isAppOfArity ``Loop.range 5 then
      let #[S, lo, hi, init, body] := e.getAppArgs | unreachable!
      let .lam ni ti (.lam na ta _ _) _ := body
        | throwError "fn_to_mem: a loop body is not a function of the index and the state"
      let (init', pinit) ← memTele parts l init
      let (body', h) ← withLocalDecl ni .default ti fun i => withLocalDecl na .default ta fun s => do
        let le ← mkAppM ``LE.le #[lo, i]
        let lt ← mkAppM ``LT.lt #[i, hi]
        withLocalDecl `h₁ .default le fun h₁ => withLocalDecl `h₂ .default lt fun h₂ => do
          let (B, pb) ← memTele parts l (body.beta #[i, s])
          return (← mkLambdaFVars #[i, s] B, ← mkLambdaFVars #[i, s, h₁, h₂] pb)
      let pbody ← mkAppOptM ``Loop.range_congr #[S, lo, hi, init', body, body', h]
      let pre ← mkCongrArg (← withLocalDecl `a .default S fun a => do
        mkLambdaFVars #[a] (← mkAppOptM ``Loop.range #[S, lo, hi, a, body])) pinit
      let e' ← mkAppOptM ``Loop.range #[S, lo, hi, init', body']
      return (e', ← mkExpectedTypeHint (← mkEqTrans pre pbody) (← mkEq e e'))
    memLeaf parts l e

/-- `fn_to_mem` (conv): moves the reads of every `F64Array` variable in context into the buffer
`Mem.pack [x₀.1, x₁.1, …]`, bound by a `let mem` at the top of the term. Exact. -/
elab "fn_to_mem" : conv => withMainContext do
  let lhs ← Conv.getLhs
  let mut parts : Array MemPart := #[]
  let mut off : Option Expr := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    unless ty.isAppOfArity ``F64Array 1 do continue
    let n := ty.appArg!
    parts := parts.push { x := d.toExpr, n, off }
    let sz ← mkAppM ``HMul.hMul #[mkNatLit 8, n]
    off := some (← match off with | none => pure sz | some o => mkAppM ``HAdd.hAdd #[o, sz])
  if parts.isEmpty then throwError "fn_to_mem: no F64Array variable in context"
  let l ← parts.mapM fun p => mkAppM ``Subtype.val #[p.x]
  let (e', pf) ← memTele parts l (← instantiateMVars lhs)
  let mem ← mkAppM ``Mem.pack #[← mkListLit (mkConst ``Mem) l.toList]
  let body ← kabstract e' mem
  let e'' := Expr.letE `mem (mkConst ``Mem) mem body false
  Conv.updateLhs e'' (← mkExpectedTypeHint pf (← mkEq lhs e''))

end Plato
