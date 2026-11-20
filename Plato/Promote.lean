import Plato.Buffer
import Plato.Loop
import Plato.ToMem

/-!
`promote_slots`: the conv tactic that keeps a loop's fixed array slots in the loop state. In a loop
whose state is a `PackedArray`, the slots are the indices written by `x.set k y` that do not
depend on the loop's variables. The loop's state becomes the tuple of the slots' values and the
array; the body reads and writes the tuple's components instead of the slots, and the slots are
written back to the array after the loop. Exact, by `Loop.range_map`. Compiled code keeps the
slots in registers, which the target's alias analysis cannot do when other elements of the same
array are written in the loop. See `promote_slots` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Tactic

/-- The components of a right-nested tuple `p : α × … × α × S` with `m` scalars: `p.1`, `p.2.1`,
…, and the last is the array. -/
def tupleProjs (p : Expr) (m : ℕ) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut cur := p
  for _ in [0:m] do
    out := out.push (← mkAppM ``Prod.fst #[cur])
    cur ← mkAppM ``Prod.snd #[cur]
  return out.push cur

/-- The tuple `(v₁, …, v_m, x)`. -/
def mkTuple (vs : Array Expr) (x : Expr) : MetaM Expr :=
  vs.foldrM (fun v acc => mkAppM ``Prod.mk #[v, acc]) x

/-- `x.set k₁ v₁ … .set k_m v_m`. -/
def setAll (x : Expr) (ks vs : Array Expr) : MetaM Expr := do
  let mut cur := x
  for k in ks, v in vs do
    cur ← mkAppM ``PackedArray.set #[cur, k, v]
  return cur

/-- The slot indices of a loop body `B` with state `x`: the indices `k` of writes `_.set k _`
whose free variables are all bound outside the body. -/
partial def findSlots (B : Expr) (inner : Array FVarId) : MetaM (Array Expr) := do
  let rec go (e : Expr) (inner : Array FVarId) (acc : Array Expr) : MetaM (Array Expr) := do
    match e with
    | .letE n ty v b _ =>
      let acc ← go v inner acc
      withLetDecl n ty v fun x => go (b.instantiate1 x) (inner.push x.fvarId!) acc
    | .mdata _ b => go b inner acc
    | _ =>
      let acc ← e.getAppArgs.foldlM (fun acc a => go a inner acc) acc
      if e.isAppOfArity ``PackedArray.set 6 then
        let k := e.getArg! 4
        if !k.hasLooseBVars && !inner.any k.containsFVar && !acc.contains k then
          return acc.push k
      return acc
  go B inner #[]

/-- State of the walk that builds the promoted body: the slot indices, the slots' current
values, the array's current value, the variable that stands for the original state, and the
indices of array writes seen so far (zeta-reduced). -/
structure PromState where
  slots : Array Expr
  vals : Array Expr
  cur : Expr
  orig : Expr
  others : Array Expr

/-- Replaces each read `orig.get k` in `v`: a slot by its current value, another index by a
read of the current array. Fails if `v` uses the state otherwise. -/
def promRead (st : PromState) (v : Expr) : MetaM Expr := do
  let v' ← Meta.transform v (post := fun e => do
    unless e.isAppOfArity ``PackedArray.get 5 do return .continue
    unless e.getArg! 3 == st.orig do return .continue
    let k := e.getArg! 4
    match st.slots.idxOf? k with
    | some i => return .done st.vals[i]!
    | none => return .done (← mkAppM ``PackedArray.get #[st.cur, k]))
  if v'.containsFVar st.orig.fvarId! then
    throwError "promote_slots: the loop state is used other than by `get` and `set` in{indentExpr v}"
  return v'

/-- Applies a write `orig.set k y` to the walk state; `k₀` is the index zeta-reduced. A slot write
updates the slot's value, another write the array (bound to a `let` named `n` by `k`). -/
def promWrite (st : PromState) (e : Expr) (n : Name) (k : PromState → Expr → MetaM Expr) :
    MetaM Expr := do
  let #[_, _, _, x, idx, y] := e.getAppArgs | throwError "promote_slots: not a write{indentExpr e}"
  unless x == st.orig do
    throwError "promote_slots: a write is not to the loop's current state{indentExpr e}"
  let y' ← promRead st y
  match st.slots.idxOf? idx with
  | some i => k { st with vals := st.vals.set! i y' } st.orig
  | none =>
    let v ← mkAppM ``PackedArray.set #[st.cur, idx, y']
    let idx₀ ← zetaReduce idx
    withLetDecl n (← inferType v) v fun c => do
      mkLetFVars #[c] (← k { st with cur := c, others := st.others.push idx₀ } st.orig)

/-- The promoted body: walks the `let` chain of the body, threading the slots' values and the
array, and ends in the tuple. Returns the body and the indices of the array writes. -/
partial def promBody (st : PromState) (e : Expr) : MetaM (Expr × Array Expr) := do
  let others ← IO.mkRef (#[] : Array Expr)
  let rec go (st : PromState) (e : Expr) : MetaM Expr := do
    match e with
    | .letE n ty v b _ =>
      if ← isPackedArray ty then
        promWrite st v n fun st' _ =>
          withLocalDecl n .default ty fun s => go { st' with orig := s } (b.instantiate1 s)
      else
        let v' ← promRead st v
        withLetDecl n ty v' fun x => do mkLetFVars #[x] (← go st (b.instantiate1 x))
    | .mdata _ b => go st b
    | _ =>
      if e == st.orig then
        others.set st.others
        mkTuple st.vals st.cur
      else if e.isAppOfArity ``PackedArray.set 6 then
        promWrite st e `s fun st' orig => go st' orig
      else throwError "promote_slots: a loop body does not end in its state{indentExpr e}"
  let B ← go st e
  return (B, ← others.get)

/-- Runs `tac` on a goal of type `ty`, returning the proof. -/
def proveBy (ty : Expr) (tac : TacticM Unit) : TacticM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  let gs ← Tactic.run g.mvarId! tac
  unless gs.isEmpty do throwError "promote_slots: could not prove{indentExpr ty}"
  instantiateMVars g

/-- Promotes the slots of `range lo hi init body` with a `PackedArray` state, in a context that
holds the bounds of the enclosing loops. Returns the new term and a proof of equality, or `none`
if the loop has no slots. -/
def promoteLoop (S lo hi init body : Expr) : TacticM (Option (Expr × Expr)) := do
  unless ← isPackedArray S do return none
  let .lam ni ti (.lam na _ _ _) _ := body | return none
  let (slots, T, body', others) ← withLocalDecl ni .default ti fun i =>
      withLocalDecl na .default S fun x => do
    let B := body.beta #[i, x]
    let slots ← findSlots B #[i.fvarId!, x.fvarId!]
    if slots.isEmpty then return (slots, S, body, #[])
    let α := (← whnfR S).getArg! 0
    let T := (List.replicate slots.size α).foldr (fun a acc => mkApp2 (mkConst ``Prod [0, 0]) a acc) S
    withLocalDecl `p .default T fun p => do
      let ps ← tupleProjs p slots.size
      let st : PromState := { slots, vals := ps.pop, cur := ps.back!, orig := x, others := #[] }
      let (B', others) ← promBody st B
      let others := others.map (·.abstract #[i])
      return (slots, T, ← mkLambdaFVars #[i, p] B', others)
  if slots.isEmpty then return none
  let m := slots.size
  let α := (← whnfR S).getArg! 0
  -- g p = p.last.set k₁ p.1 … .set k_m p.m
  let g ← withLocalDecl `p .default T fun p => do
    let ps ← tupleProjs p m
    mkLambdaFVars #[p] (← setAll ps.back! slots ps.pop)
  let init' ← mkTuple (← slots.mapM fun k => mkAppM ``PackedArray.get #[init, k]) init
  -- init = g init'
  let hinit ← proveBy (← mkEq init (g.beta #[init'])) do
    evalTactic (← `(tactic| simp only [PackedArray.set_get_self]))
  -- ∀ i p, lo ≤ i → i < hi → body i (g p) = g (body' i p)
  let hbody ← withLocalDecl ni .default ti fun i => withLocalDecl `p .default T fun p => do
    let le ← mkAppM ``LE.le #[lo, i]
    let lt ← mkAppM ``LT.lt #[i, hi]
    withLocalDecl `h₁ .default le fun h₁ => withLocalDecl `h₂ .default lt fun h₂ => do
      let goal ← zetaReduce (← mkEq (body.beta #[i, g.beta #[p]]) (g.beta #[body'.beta #[i, p]]))
      let slots₀ ← slots.mapM fun k => (zetaReduce k : MetaM Expr)
      let others := others.map (·.instantiate1 i)
      -- oriented commutations: other writes move inside the slot writes, and slot writes sort
      let pairs := (slots₀.toList.flatMap fun ks => others.toList.map fun ko => (ks, ko)) ++
        ((List.range m).flatMap fun a => (List.range a).map fun b => (slots₀[a]!, slots₀[b]!))
      let comms ← pairs.toArray.mapM fun (ka, kb) => do
        let hne ← proveBy (← mkAppM ``Ne #[ka, kb]) (evalTactic (← `(tactic| omega)))
        withLocalDecl `y .default S fun y => withLocalDecl `v .default α fun v =>
            withLocalDecl `w .default α fun w => do
          mkLambdaFVars #[y, v, w] (← mkAppM ``PackedArray.set_set_comm #[y, v, w, hne])
      let pf ← proveBy goal do
        let mut g ← getMainGoal
        let mut names := #[]
        for c in comms, idx in [0:comms.size] do
          let n := Name.mkSimple s!"comm{idx}"
          g ← (← g.assert n (← inferType c) c).intro1P <&> (·.2)
          names := names.push (mkIdent n)
        replaceMainGoal [g]
        evalTactic (← `(tactic| simp (disch := omega) only
          [PackedArray.get_set_same, PackedArray.get_set_ne, PackedArray.set_set_same,
           $[$names:ident],*]))
      mkLambdaFVars #[i, p, h₁, h₂] pf
  let pmap ← mkAppOptM ``Loop.range_map #[S, T, g, lo, hi, init', body, body', hbody]
  let r ← mkAppOptM ``Loop.range #[T, lo, hi, init', body']
  let e' ← withLetDecl `p T r fun p => do
    let ps ← tupleProjs p m
    mkLetFVars #[p] (← setAll ps.back! slots ps.pop)
  let pre ← mkCongrArg (← withLocalDecl `a .default S fun a => do
    mkLambdaFVars #[a] (← mkAppOptM ``Loop.range #[S, lo, hi, a, body])) hinit
  let pf ← mkEqTrans pre pmap
  return some (e', ← mkExpectedTypeHint pf (← mkEq (← mkAppOptM ``Loop.range #[S, lo, hi, init, body]) e'))

/-- Applies `promoteLoop` to every loop in `e`, inner loops first, with each enclosing loop's
bounds in context. Returns the new term and a proof of equality, or `none` if nothing changed. -/
partial def promoteAll (e : Expr) : TacticM (Option (Expr × Expr)) := do
  match e with
  | .letE n ty v b _ =>
    withLetDecl n ty v fun x => do
      let some (b', pb) ← promoteAll (b.instantiate1 x) | return none
      let e' ← mkLetFVars #[x] b'
      return some (e', ← mkExpectedTypeHint (← mkLetFVars #[x] pb) (← mkEq e e'))
  | .mdata _ b => promoteAll b
  | _ =>
    unless e.isAppOfArity ``Loop.range 5 do return none
    let #[S, lo, hi, init, body] := e.getAppArgs | unreachable!
    let .lam ni ti (.lam na _ _ _) _ := body | return none
    -- inner loops first, under the bounds of this loop's index
    let inner ← withLocalDecl ni .default ti fun i => withLocalDecl na .default S fun s => do
      let le ← mkAppM ``LE.le #[lo, i]
      let lt ← mkAppM ``LT.lt #[i, hi]
      withLocalDecl `h₁ .default le fun h₁ => withLocalDecl `h₂ .default lt fun h₂ => do
        let some (B', pB) ← promoteAll (body.beta #[i, s]) | return none
        return some (← mkLambdaFVars #[i, s] B', ← mkLambdaFVars #[i, s, h₁, h₂] pB)
    let (body₁, p₁) ← match inner with
      | some (body', h) =>
        pure (body', ← mkAppOptM ``Loop.range_congr #[S, lo, hi, init, body, body', h])
      | none => pure (body, ← mkEqRefl e)
    let e₁ ← mkAppOptM ``Loop.range #[S, lo, hi, init, body₁]
    match ← promoteLoop S lo hi init body₁ with
    | some (e₂, p₂) => return some (e₂, ← mkEqTrans p₁ p₂)
    | none => return inner.map fun _ => (e₁, p₁)

/-- `promote_slots` (conv): in each loop whose state is a `PackedArray`, keeps the slots written
at indices that do not depend on the loop in the loop state, and writes them back after the
loop. Side conditions (the slots are distinct from each other and from the other writes, and in
bounds) are proven by `omega` from the loop bounds. Exact. -/
elab "promote_slots" : conv => withMainContext do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let some (e', pf) ← promoteAll lhs | throwError "promote_slots: no loop with slots"
  Conv.updateLhs e' pf

end Plato
