import Plato.Bounds
import Plato.Loop

/-!
`nat_to_u64`: the conv tactic that turns natural-number arithmetic into `UInt64` arithmetic. Each
natural-number input `N` becomes `let n := N.toUInt64`, each natural-number `let` and loop
becomes its `UInt64` version, and each read `b.read α a` becomes `b.load α A` with
`A.toNat = a`. Exact: each sum and product is proven below `2 ^ 64` by `discharge_bounds`, from
the loop bounds and the function's precondition. See `nat_to_u64` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Tactic

/-- A natural number below `2 ^ 64` is the value of its `UInt64`. -/
theorem eq_toNat_toUInt64 {a : ℕ} (h : a < 2 ^ 64) : a = a.toUInt64.toNat := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- A sum below `2 ^ 64` of values of `UInt64`s is the value of their wrapping sum. -/
theorem add_eq_toNat {a b : ℕ} {A B : UInt64} (ha : a = A.toNat) (hb : b = B.toNat)
    (h : a + b < 2 ^ 64) : a + b = (A + B).toNat := by
  rw [UInt64.toNat_add, ← ha, ← hb, Nat.mod_eq_of_lt h]

/-- A product below `2 ^ 64` of values of `UInt64`s is the value of their wrapping product. -/
theorem mul_eq_toNat {a b : ℕ} {A B : UInt64} (ha : a = A.toNat) (hb : b = B.toNat)
    (h : a * b < 2 ^ 64) : a * b = (A * B).toNat := by
  rw [UInt64.toNat_mul, ← ha, ← hb, Nat.mod_eq_of_lt h]

/-- A natural-number loop whose bounds are values of `UInt64`s is the `UInt64` loop, given a
body that agrees on the visited indices. -/
theorem range_eq_rangeU64_of {S : Type*} {lo hi : ℕ} {L H : UInt64} {init init' : S}
    {body : ℕ → S → S} {body' : UInt64 → S → S} (hlo : lo = L.toNat) (hhi : hi = H.toNat)
    (hinit : init = init')
    (h : ∀ i (I : UInt64) s, i = I.toNat → lo ≤ i → i < hi → body i s = body' I s) :
    Loop.range lo hi init body = Loop.rangeU64 L H init' body' := by
  subst hlo hhi hinit
  unfold Loop.rangeU64
  apply Loop.range_congr
  intro i s h1 h2
  exact h i i.toUInt64 s (eq_toNat_toUInt64 (by have := H.toNat_lt; omega)) h1 h2

/-- Proves `goal` by `discharge_bounds` in the current context, or fails naming the goal. -/
def proveBound (goal : Expr) : Term.TermElabM Expr := do
  let m ← mkFreshExprMVar goal
  let gs ← Tactic.run m.mvarId! (evalTactic (← `(tactic| discharge_bounds)))
  unless gs.isEmpty do throwError "could not prove{indentExpr goal}"
  instantiateMVars m

/-- The natural-number variables in scope, each with its `UInt64`, a proof of `x = X.toNat`,
and whether it is bound inside the term (an input such as `N` may stay in types). -/
abbrev U64Map := Array (Expr × Expr × Expr × Bool)

/-- Converts a natural-number term to `U` with a proof of `e = U.toNat`. -/
partial def u64Nat (vars : U64Map) (e : Expr) : TacticM (Expr × Expr) := do
  if let some (_, X, hX, _) := vars.find? (·.1 == e) then return (X, hX)
  if let some k := e.nat? then
    let U ← mkNumeral (mkConst ``UInt64) k
    return (U, ← mkDecideProof (← mkEq e (← mkAppM ``UInt64.toNat #[U])))
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    let isAdd := e.isAppOf ``HAdd.hAdd
    let (A, ha) ← u64Nat vars a
    let (B, hb) ← u64Nat vars b
    let h ← proveBound (← mkAppM ``LT.lt #[e, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
    let U ← mkAppM (if isAdd then ``HAdd.hAdd else ``HMul.hMul) #[A, B]
    return (U, ← mkAppM (if isAdd then ``add_eq_toNat else ``mul_eq_toNat) #[ha, hb, h])
  | _ => throwError "nat_to_u64: not a sum, product, literal or variable:{indentExpr e}"

/-- Whether `e` mentions a read, a write or a variable bound inside the term. -/
def needsU64 (vars : U64Map) (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``ByteArray.read 4 || t.isAppOfArity ``ByteArray.write 5 ||
    vars.any fun (x, _, _, inner) => inner && x == t).isSome

mutual

/-- Converts a term of another type: each read `b.read α a` becomes `b.load α A`, and each write
`b.write a x` becomes `b.store A x`; an argument may be a loop, such as the buffer read back by
`PackedArray.ofBuf`. Returns the new term and a proof of `e = e'`. -/
partial def u64Val (vars : U64Map) (e : Expr) : TacticM (Expr × Expr) := do
  unless needsU64 vars e do return (e, ← mkEqRefl e)
  if e.isAppOfArity ``ByteArray.read 4 then
    let (A, pa) ← u64Nat vars e.appArg!
    let #[b, α, inst, _] := e.getAppArgs | unreachable!
    let e' := mkApp4 (mkConst ``ByteArray.load) b α inst A
    return (e', ← mkExpectedTypeHint (← mkCongrArg e.appFn! pa) (← mkEq e e'))
  if e.isAppOfArity ``ByteArray.write 5 then
    let #[α, inst, b, a, x] := e.getAppArgs | unreachable!
    let (b', pb) ← u64Val vars b
    let (A, pa) ← u64Nat vars a
    let (x', px) ← u64Val vars x
    let e' := mkApp5 (mkConst ``ByteArray.store) α inst b' A x'
    -- `b'.store A x'` is `b'.write A.toNat x'` by definition.
    let wr := mkApp2 (mkConst ``ByteArray.write) α inst
    let pf ← mkCongr (← mkCongr (← mkCongrArg wr pb) pa) px
    return (e', ← mkExpectedTypeHint pf (← mkEq e e'))
  match e with
  | .app f a =>
    let (f', pf) ← u64Val vars f
    let (a', pa) ← u64Tele vars a
    return (.app f' a', ← mkCongr pf pa)
  | _ => throwError "nat_to_u64: cannot convert{indentExpr e}"

/-- Walks `e` through `let`s and loops. A natural-number `let x := v` becomes `let X := V` with
`V.toNat = v`, and `x = v` and `x = X.toNat` are kept in context for the bounds; a loop
`Loop.range` becomes `Loop.rangeU64`. Returns the new term and a proof of `e = e'`. -/
partial def u64Tele (vars : U64Map) (e : Expr) : TacticM (Expr × Expr) := do
  match e with
  | .letE n ty v b _ =>
    if ty.isConstOf ``Nat then
      let (V, pv) ← u64Nat vars v
      withLocalDecl n .default ty fun x => do
       let hxTy ← mkEq x v
       withLocalDecl `hx .default hxTy fun hx =>
        withLocalDecl n .default (mkConst ``UInt64) fun X => do
          withLocalDecl `hX .default (← mkEq x (← mkAppM ``UInt64.toNat #[X])) fun hX => do
            let (B, pb) ← u64Tele (vars.push (x, X, hX, true)) (b.instantiate1 x)
            let e' := Expr.letE n (mkConst ``UInt64) V (B.abstract #[X]) false
            -- (let x := v; b) = b[v] = B[V] = (let X := V; B)
            let pf := mkAppN (← mkLambdaFVars #[x, hx, X, hX] pb) #[v, ← mkEqRefl v, V, pv]
            return (e', ← mkExpectedTypeHint pf (← mkEq e e'))
    else
      let (v', pv) ← u64Tele vars v
      withLocalDecl n .default ty fun x => do
        let (B, pb) ← u64Tele vars (b.instantiate1 x)
        let e' := Expr.letE n ty v' (B.abstract #[x]) false
        let p1 ← mkCongrArg (.lam n ty b .default) pv
        let p2 ← mkCongrFun (← mkFunExt (← mkLambdaFVars #[x] pb)) v'
        return (e', ← mkExpectedTypeHint (← mkEqTrans p1 p2) (← mkEq e e'))
  | _ =>
    if e.isAppOfArity ``Loop.range 5 then
      let #[S, lo, hi, init, body] := e.getAppArgs | unreachable!
      let .lam ni ti (.lam na ta _ _) _ := body
        | throwError "nat_to_u64: a loop body is not a function of the index and the state"
      let (L, plo) ← u64Nat vars lo
      let (H, phi) ← u64Nat vars hi
      let (init', pinit) ← u64Tele vars init
      let (body', h) ← withLocalDecl ni .default ti fun i =>
        withLocalDecl ni .default (mkConst ``UInt64) fun I =>
        withLocalDecl na .default ta fun s => do
          let hITy ← mkEq i (← mkAppM ``UInt64.toNat #[I])
          let le ← mkAppM ``LE.le #[lo, i]
          let lt ← mkAppM ``LT.lt #[i, hi]
          withLocalDecl `hI .default hITy fun hI =>
          withLocalDecl `h₁ .default le fun h₁ =>
          withLocalDecl `h₂ .default lt fun h₂ => do
            let (B, pb) ← u64Tele (vars.push (i, I, hI, true)) (body.beta #[i, s])
            return (← mkLambdaFVars #[I, s] B, ← mkLambdaFVars #[i, I, s, hI, h₁, h₂] pb)
      let pf ← mkAppOptM ``range_eq_rangeU64_of
        #[S, lo, hi, L, H, init, init', body, body', plo, phi, pinit, h]
      return (← mkAppOptM ``Loop.rangeU64 #[S, L, H, init', body'], pf)
    u64Val vars e

end

/-- `nat_to_u64` (conv): binds `let n := N.toUInt64` for each natural-number variable `N` in
context and converts the term's natural-number arithmetic, loops and reads to `UInt64`. Exact,
given that nothing reaches `2 ^ 64`, which `discharge_bounds` proves. -/
elab "nat_to_u64" : conv => withMainContext do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let mut ins := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type).isConstOf ``Nat then ins := ins.push d.toExpr
  -- Each input `N` gets a `UInt64` variable `n` with `hN : N = n.toNat`.
  let rec go (k : ℕ) (vars : U64Map) : TacticM (Expr × Expr) := do
    if h : k < ins.size then
      let N := ins[k]
      let nm := (← N.fvarId!.getUserName).toString.toLower.toName
      -- Proven before `hN` is in context, so the proof cannot use it.
      let hlt ← proveBound (← mkAppM ``LT.lt #[N, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
      withLocalDecl nm .default (mkConst ``UInt64) fun X => do
        withLocalDecl `hN .default (← mkEq N (← mkAppM ``UInt64.toNat #[X])) fun hN => do
          let (B, pb) ← go (k + 1) (vars.push (N, X, hN, false))
          let V ← mkAppM ``Nat.toUInt64 #[N]
          let e' := Expr.letE nm (mkConst ``UInt64) V (B.abstract #[X]) false
          let pf := mkAppN (← mkLambdaFVars #[X, hN] pb) #[V, ← mkAppM ``eq_toNat_toUInt64 #[hlt]]
          return (e', ← mkExpectedTypeHint pf (← mkEq lhs e'))
    else
      u64Tele vars lhs
  let (e', pf) ← go 0 #[]
  Conv.updateLhs e' pf

end Plato
