import Plato.Session
import Plato.LLVM.Semantics
import Plato.LLVM.Print
import PlatoRuntime

/-!
The translator from Base to LLVM, `plato_lower NAME := PREV as "symbol"`, for straight-line
Base terms over Float64: a function of `F64` arguments whose body is `let`s of float operations,
constants and variables. The result is one block. The stage `NAME` calls the LLVM program
through the semantics, and `NAME.eq : PREV = NAME` is checked by the kernel running the
interpreter on symbolic arguments. Also `plato_native`, which makes a lowered stage callable
through the JIT runtime.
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
    -- Compiled, so `plato_native` can evaluate it.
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

/-- `plato_native NAME := STAGE` makes the stage `STAGE` from `plato_lower` callable: `NAME` equals
`STAGE` (`NAME.eq`, by `rfl`) and carries its certificate, and runs as `NAME.run`, which calls the
JIT-compiled LLVM program through the runtime. `NAME.llvmText` is the compiled module. Trusted:
see "The native boundary" in `docs/SPEC.md`. -/
syntax (name := platoNative) (docComment)? "plato_native " ident " := " ident : command

@[command_elab platoNative]
def elabPlatoNative : CommandElab := fun stx => do
  let name := stx[2].getId
  let stage : Ident := ⟨stx[4]⟩
  let f ← liftTermElabM do unsafe evalExpr Func (mkConst ``Func) (mkConst (stage.getId ++ `llvm))
  let text := f.printModule
  let n := mkIdent name
  let xs := (List.range f.params.length).toArray.map fun i => mkIdent (.mkSimple s!"x{i}")
  let binders ← xs.mapM fun x => `(Lean.Parser.Term.funBinder| $x:ident)
  let mut args ← `(FloatArray.emptyWithCapacity $(quote f.params.length))
  for x in xs do args ← `(($args).push (Float.ofBits (F64.toUInt64 $x)))
  let textId := mkIdent (name ++ `llvmText)
  let keyId := mkIdent (name ++ `key)
  elabCommand (← `(/-- The LLVM module the JIT runtime compiles. -/
    def $textId : String := $(quote text)))
  elabCommand (← `(/-- The runtime's cache key of the module. -/
    def $keyId : UInt64 := UInt64.ofNat $(quote (Plato.Runtime.key text).toNat)))
  elabCommand (← `(/-- Calls the JIT-compiled code, passing each value as its bits. -/
    def $(mkIdent (name ++ `run)) : type_of% $stage := fun $binders* =>
      F64.ofUInt64 (Plato.Runtime.call
        (Plato.Runtime.entryPure $keyId $textId $(quote f.entryName)) $args)))
  elabCommand (← `(@[implemented_by $(mkIdent (name ++ `run))] noncomputable def $n : type_of% $stage := $stage))
  liftTermElabM do
    addStageDoc name stx[0]
    let eqTy ← mkEq (mkConst stage.getId) (mkConst name)
    addStageThm (name ++ `eq) eqTy (← mkExpectedTypeHint (← mkEqRefl (mkConst stage.getId)) eqTy)
    addStageChain name stage.getId (← mkAppM ``Cert.exact #[mkConst (name ++ `eq)])

end Plato.LLVM
