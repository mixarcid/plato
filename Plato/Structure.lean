import Mathlib

/-!
Transformations of the structure of definitions: `inline`, `let_intro`, `rewrite_by`.
See "Structure of definitions" in `docs/TRANSFORMATIONS.md`.

`inline f` is the conv tactic `unfold f`, and `rewrite_by` is Mathlib's conv tactic
`equals e => tac`; neither needs code here.
-/

namespace Plato

open Lean Meta Elab Tactic Conv

/-- Whether `s` may be named by `let_intro`: an application with no loose bound variables that
is not a numeral, a type, a function, a proof or an instance. -/
def letCandidate (s : Expr) : MetaM Bool := do
  if !s.isApp || s.hasLooseBVars || s.nat?.isSome || s.isAppOf ``OfNat.ofNat then return false
  let ty ← inferType s
  let ty ← whnfR ty
  if ty.isSort || ty.isForall || (← isProp ty) || (← isClass? ty).isSome then return false
  return true

/-- Counts the occurrences of each `let_intro` candidate in `e`, in explicit arguments only, so
that values appearing only in types (such as an array's size) are not named. -/
def countCandidates (e : Expr) : MetaM (Std.HashMap Expr Nat) := do
  let mut counts : Std.HashMap Expr Nat := {}
  let mut todo := #[e]
  while h : todo.size > 0 do
    let t := todo[todo.size - 1]
    todo := todo.pop
    if ← letCandidate t then counts := counts.insert t (counts.getD t 0 + 1)
    match t with
    | .app .. =>
      let fn := t.getAppFn
      let args := t.getAppArgs
      todo := todo.push fn
      let explicit ← try
          let info ← getFunInfoNArgs fn args.size
          pure (info.paramInfo.map (·.binderInfo.isExplicit))
        catch _ => pure #[]
      for i in [:args.size] do
        if explicit.getD i true then todo := todo.push args[i]!
    | .lam _ d b _ | .forallE _ d b _ => todo := todo.push d |>.push b
    | .letE _ ty v b _ => todo := todo.push ty |>.push v |>.push b
    | .mdata _ b => todo := todo.push b
    | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return counts

/-- One `let_intro` step: names the largest candidate occurring at least twice in `e`, as
`let x := s; e[x]`, placed outermost. Returns `none` when nothing repeats. -/
def letIntroStep (e : Expr) (name : Name) : MetaM (Option Expr) := do
  let counts ← countCandidates e
  let mut best : Option Expr := none
  for (s, c) in counts do
    if c ≥ 2 then
      if best.all (fun b => b.approxDepth < s.approxDepth ||
          (b.approxDepth == s.approxDepth && b.sizeWithoutSharing < s.sizeWithoutSharing)) then
        best := some s
  let some s := best | return none
  let ty ← inferType s
  withLetDecl name ty s fun x => do
    let b := e.replace fun t => if t == s then some x else none
    return some (← mkLetFVars #[x] b)

/-- `let_intro`: repeatedly names the largest subterm that occurs more than once, so it is
computed once. The result is definitionally equal (by zeta reduction), so the proof is `rfl`.
Exact. -/
elab "let_intro" : conv => do
  let mut e ← instantiateMVars (← getLhs)
  let mut i := 0
  while true do
    let some e' ← letIntroStep e (Name.mkSimple s!"t{i}") | break
    e := e'
    i := i + 1
  changeLhs e

end Plato
