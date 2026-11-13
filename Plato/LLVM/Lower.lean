import Plato.Session
import Plato.LLVM.Semantics
import Plato.LLVM.Print

/-!
The translator from Base to LLVM, `plato_lower NAME := PREV as "symbol"`, for straight-line
Base terms over Float64: a function of `F64` arguments whose body is `let`s of float operations,
constants and variables. The result is one block. The stage `NAME` calls the LLVM program
through the semantics, and `NAME.eq : PREV = NAME` is checked by the kernel running the
interpreter on symbolic arguments. Also `#plato_emit`, which writes the LLVM text to a file.
-/

namespace Plato.LLVM

open Lean Meta Elab Command

/-- The Float64 result of a call, or `0` bits if it got stuck. -/
def resultF64 : Option Val → F64
  | some (.f64 x) => x
  | _ => ⟨0⟩

/-- The translator's state: the instructions emitted so far, each with its register. -/
abbrev LowerM := StateT (Array (Nat × Inst)) MetaM

/-- Emits an instruction into a fresh register and returns it as an operand. -/
def emit (i : Inst) : LowerM Operand := do
  let r := (← get).size
  modify (·.push (r, i))
  return .reg r

/-- The binary float operations of Base, by the head of the arithmetic notation. -/
def binOps : List (Name × FOp) :=
  [(``HAdd.hAdd, .fadd), (``HSub.hSub, .fsub), (``HMul.hMul, .fmul), (``HDiv.hDiv, .fdiv)]

/-- Translates a Base term over Float64 to instructions, returning the operand holding its
value. `vars` maps the variables in scope to operands. Fails on the first construct that is not
straight-line Base. -/
partial def lowerExpr (vars : Std.HashMap FVarId Operand) (e : Expr) : LowerM Operand := do
  let notBase {α} : LowerM α :=
    throwError "plato_lower: not a straight-line Base term over Float64:{indentExpr e}"
  match e with
  | .fvar x => match vars[x]? with
    | some o => return o
    | none => notBase
  | .mdata _ b => lowerExpr vars b
  | .letE n ty v b _ =>
    let o ← lowerExpr vars v
    withLocalDecl n .default ty fun x =>
      lowerExpr (vars.insert x.fvarId! o) (b.instantiate1 x)
  | _ =>
    let args := e.getAppArgs
    let .const fn _ := e.getAppFn | notBase
    if fn == ``F64.ofUInt64 && args.size == 1 then
      let some n := (← instantiateMVars args[0]!).getAppArgs[1]?.bind (·.rawNatLit?) | notBase
      return .cF64 n.toUInt64
    unless ← isDefEq (← inferType e) (mkConst ``F64) do notBase
    if let some (_, op) := binOps.find? (·.1 == fn) then
      unless args.size == 6 do notBase
      let a ← lowerExpr vars args[4]!
      let b ← lowerExpr vars args[5]!
      return ← emit (.fbin op .f64 a b)
    if fn == ``Neg.neg && args.size == 3 then
      return ← emit (.fneg .f64 (← lowerExpr vars args[2]!))
    notBase

/-- Translates `fun x₀ … xₙ => body` with Float64 arguments and result to an LLVM function. -/
def lowerFunc (name : String) (f : Expr) : MetaM Func :=
  lambdaTelescope f fun xs body => do
    for x in xs do
      unless ← isDefEq (← inferType x) (mkConst ``F64) do
        throwError "plato_lower: argument {x} is not a Float64"
    let vars := Std.HashMap.ofList (xs.toList.zipIdx.map fun (x, i) => (x.fvarId!, Operand.arg i))
    let (ret, insts) ← (lowerExpr vars body).run #[]
    return { name, params := xs.toList.map fun _ => .f64, retTy := .f64,
             blocks := [{ insts := insts.toList, term := .ret .f64 ret }] }

/-- `plato_lower NAME := PREV as "symbol"` translates the straight-line Base function `PREV` to
the LLVM function `NAME.llvm` named `symbol`, and defines `NAME` as the call of `NAME.llvm`
through the semantics, with `NAME.eq : PREV = NAME` by `rfl`. -/
syntax (name := platoLower) (docComment)? "plato_lower " ident " := " ident " as " str : command

@[command_elab platoLower]
def elabPlatoLower : CommandElab := fun stx => do
  let name := stx[2].getId
  let prev := stx[4].getId
  let some sym := stx[6].isStrLit? | throwError "plato_lower: expected a symbol name"
  liftTermElabM do
    let info ← getConstInfoDefn prev
    let func ← lowerFunc sym info.value
    -- Compiled, so `#plato_emit` can evaluate it.
    addAndCompile <| .defnDecl {
      name := name ++ `llvm, levelParams := [], type := mkConst ``Func, value := toExpr func
      hints := .abbrev, safety := .safe }
    -- NAME := fun xs => resultF64 (call NAME.llvm [.f64 x₀, …] 1)
    let val ← lambdaTelescope info.value fun xs _ => do
      let args ← mkListLit (mkConst ``Val) (← xs.toList.mapM fun x => mkAppM ``Val.f64 #[x])
      let c ← mkAppM ``call #[mkConst (name ++ `llvm), args, mkNatLit 1]
      mkLambdaFVars xs (← mkAppM ``resultF64 #[c])
    addStageDef name info.type val
    addStageDoc name stx[0]
    -- The kernel checks this by unfolding both sides and running the interpreter.
    let eqTy ← mkEq (mkConst prev) (mkConst name)
    addStageThm (name ++ `eq) eqTy (← mkExpectedTypeHint (← mkEqRefl (mkConst prev)) eqTy)
    addStageChain name prev (← mkAppM ``Cert.exact #[mkConst (name ++ `eq)])

/-- `#plato_emit NAME "path"` writes the LLVM text of `NAME.llvm` to `path`, relative to the
package root, if it differs from what is there. -/
elab "#plato_emit " n:ident path:str : command => liftTermElabM do
  let f ← unsafe evalExpr Func (mkConst ``Func) (mkConst (n.getId ++ `llvm))
  let text := f.print
  let p : System.FilePath := path.getString
  if ← p.pathExists then
    if (← IO.FS.readFile p) == text then return
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p text

/-- `plato_native NAME` binds the stage `NAME` from `plato_lower` to its native code: it declares
`NAME.native` over Lean's `Float` with `@[extern]`, the wrapper `NAME.run` that converts through
bits, and makes `NAME` run as `NAME.run`. The code must be linked into the executable. Trusted:
see "The native boundary" in `docs/SPEC.md`. -/
elab "plato_native " n:ident : command => do
  let name := n.getId
  let f ← liftTermElabM do unsafe evalExpr Func (mkConst ``Func) (mkConst (name ++ `llvm))
  let native := mkIdent (name ++ `native)
  let run := mkIdent (name ++ `run)
  let xs := (List.range f.params.length).toArray.map fun i => mkIdent (.mkSimple s!"x{i}")
  -- Binders, not an arrow type: instance search for `Inhabited` gives up on long arrows.
  let floatBinders ← xs.mapM fun x => `(Lean.Parser.Term.bracketedBinderF| ($x : Float))
  let sym := Syntax.mkStrLit f.name
  elabCommand (← `(/-- The native code, compiled from the printed LLVM. -/
    @[extern $sym:str] opaque $native $floatBinders* : Float))
  let binders ← xs.mapM fun x => `(Lean.Parser.Term.funBinder| $x:ident)
  let args ← xs.mapM fun x => `(F64.toFloat $x)
  elabCommand (← `(/-- Runs the native code, converting each value through its bits. -/
    def $run : type_of% $n := fun $binders* => F64.ofFloat ($native $args*)))
  elabCommand (← `(attribute [implemented_by $run] $n))

end Plato.LLVM
