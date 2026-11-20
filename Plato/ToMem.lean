import Plato.Buffer

/-!
`fn_to_mem`: the conv tactic that turns each read `x.get k` of a `PackedArray` into a read
`x.1.read α (s * k)` of its buffer, where `s` is the byte size of `α` as a literal. Exact: the
two are equal by definition, so the stage is checked by the kernel unfolding `get`. The lowering
theorem proves the reads in bounds. See `fn_to_mem` in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Tactic

/-- The buffer read equal to the packed-array read `x.get k`, if `e` is one. -/
def bufferRead? (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``PackedArray.get 5 do return none
  let #[α, inst, _, x, k] := e.getAppArgs | return none
  let .app (.app (.const ``Subtype [u]) β) p ← whnfD (← inferType x) | return none
  let some s := (← whnfD (mkApp2 (mkConst ``Storable.size) α inst)).rawNatLit? | return none
  let off ← mkAppM ``HMul.hMul #[mkNatLit s, k]
  return some (mkApp4 (mkConst ``ByteArray.read) (mkApp3 (mkConst ``Subtype.val [u]) β p x) α inst off)

/-- `fn_to_mem` (conv): rewrites each `x.get k` of a packed array to a read of its buffer, with
the element size as a literal. Exact. -/
elab "fn_to_mem" : conv => withMainContext do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let e' ← Meta.transform lhs (post := fun e => do
    match ← bufferRead? e with
    | some r => return .done r
    | none => return .continue)
  Conv.changeLhs e'

end Plato
