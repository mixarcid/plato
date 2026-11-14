import Plato.Mem

/-!
`discharge_bounds`: the tactic that proves the bounds a lowering step needs, such as an index
below an array's length or an address below `2^64`. It unfolds local `let`s, rewrites sizes of
concatenated and packed arrays, adds `c * a + c ≤ c * b` for each product `c * a` (in the goal or a hypothesis) whose factor `a` has a
hypothesis `a < b` (the one nonlinear fact index arithmetic needs), and calls `omega`. See
`discharge_bounds` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Tactic

/-- The size of an array's bytes, for rewriting the size of a concatenation. -/
@[simp] theorem F64Array.size_val {n : ℕ} (x : F64Array n) : x.1.size = 8 * n := x.2

/-- `c * a + c ≤ c * b` from `a < b`: the bound on a product with a loop index. -/
theorem mul_add_le_of_lt {a b : ℕ} (c : ℕ) (h : a < b) : c * a + c ≤ c * b := by
  have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt h)
  rwa [Nat.mul_succ] at this

/-- The products `c * a` of natural numbers in `e`. -/
def natProducts (e : Expr) : Array (Expr × Expr) := go e #[]
where
  go (e : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
    let acc := match e.getAppFnArgs with
      | (``HMul.hMul, #[.const ``Nat [], _, _, _, c, a]) => if acc.contains (c, a) then acc else acc.push (c, a)
      | _ => acc
    match e with
    | .app f a => go a (go f acc)
    | .lam _ d b _ | .forallE _ d b _ => go b (go d acc)
    | .mdata _ b => go b acc
    | _ => acc

/-- `discharge_bounds` proves a linear bound on natural numbers, with products of a loop index
treated as described in the module docstring. -/
elab "discharge_bounds" : tactic => do
  -- Replace each variable defined by an equation `x = v` in context by `v`, and unfold local
  -- definitions, so `omega` sees what each name stands for.
  evalTactic (← `(tactic| try subst_vars))
  let g ← getMainGoal
  let g ← g.withContext do
    let ty ← zetaReduce (← instantiateMVars (← g.getType))
    g.replaceTargetDefEq ty
  replaceMainGoal [g]
  evalTactic (← `(tactic| try simp only [ByteArray.size_append, F64Array.size_val, Mem.pack, List.foldl_cons, List.foldl_nil,
    ByteArray.size_empty] at *))
  withMainContext do
    let lctx ← getLCtx
    -- The products in the goal and in the hypotheses, where `let` equations put them.
    let mut tys := #[← instantiateMVars (← (← getMainGoal).getType)]
    for d in lctx do
      unless d.isImplementationDetail do tys := tys.push (← instantiateMVars d.type)
    let prods := tys.foldl (init := #[]) fun acc ty =>
      (natProducts ty).foldl (init := acc) fun acc p => if acc.contains p then acc else acc.push p
    for (c, a) in prods do
      for d in lctx do
        if d.isImplementationDetail then continue
        let dty ← instantiateMVars d.type
        if let some (_, lhs, _) := dty.app4? ``LT.lt |>.map (fun (t, _, l, r) => (t, l, r)) then
          if lhs == a then
            let pf ← mkAppM ``mul_add_le_of_lt #[c, d.toExpr]
            let g ← getMainGoal
            let (_, g') ← (← g.assert `hmul (← inferType pf) pf).intro1P
            replaceMainGoal [g']
  evalTactic (← `(tactic| omega))

end Plato
