import Plato.Session

/-!
The trust report: `#plato_report NAME` prints, for a stage's certificate, the approximation rules
used with their counts and places, and the axioms the certificate depends on. See
"What is trusted" in `docs/SPEC.md`.
-/

namespace Plato

open Lean Meta Elab Command

/-- Reads a list of string pairs from a fully reduced `List (String × String)` term. -/
partial def readUses (e : Expr) : MetaM (List (String × String)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return []
  let some (hd, tl) := (if e.isAppOfArity ``List.cons 3 then some (e.getArg! 1, e.getArg! 2) else none)
    | throwError "plato: cannot read the rule uses from{indentExpr e}"
  let hd ← whnf hd
  unless hd.isAppOfArity ``Prod.mk 4 do throwError "plato: cannot read a rule use{indentExpr hd}"
  let str (x : Expr) : MetaM String := do
    match ← Meta.reduce x (skipTypes := true) (skipProofs := true) with
    | .lit (.strVal s) => return s
    | x => throwError "plato: a rule name or place is not a string literal{indentExpr x}"
  return (← str (hd.getArg! 2), ← str (hd.getArg! 3)) :: (← readUses tl)

/-- The trust report of a stage, as text: rule uses grouped by rule, then the axioms. -/
def trustReport (name : Name) : MetaM String := do
  let uses ← readUses (← mkAppM ``Cert.uses #[mkConst (name ++ `cert)])
  let names := uses.map Prod.fst |>.eraseDups
  let rules := if names.isEmpty then ["Approximations: none; the chain is a proven equality."] else
    "Approximations:" :: names.map fun n =>
      let places := uses.filter (·.1 == n) |>.map Prod.snd
      s!"  {n}, {places.length} use(s):\n" ++ String.intercalate "\n" (places.map ("    " ++ ·))
  let axioms ← collectAxioms (name ++ `cert)
  let axs := s!"Axioms: {axioms.toList}"
  return String.intercalate "\n" (rules ++ [axs])

/-- `#plato_report NAME` prints the trust report of stage `NAME`'s certificate. -/
elab "#plato_report " n:ident : command => do
  let s ← liftTermElabM (trustReport n.getId)
  logInfo s

end Plato
