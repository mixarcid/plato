import Plato.LLVM.Syntax

/-!
The printer from the LLVM data type to LLVM text. Registers are named `%r<n>`, arguments `%a<n>`
and blocks `bb<n>`. Float operations carry no fast-math flags.
-/

namespace Plato.LLVM

/-- The LLVM name of a type. -/
def Ty.print : Ty → String
  | .f32 => "float"
  | .f64 => "double"

/-- Hex digits of `n`, padded to `w` digits. -/
def hexDigits (n : Nat) (w : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (w - s.length) '0') ++ s

/-- An operand in LLVM syntax; a float constant is written as its 64-bit hex pattern. -/
def Operand.print : Operand → String
  | .reg n => s!"%r{n}"
  | .arg n => s!"%a{n}"
  | .cF64 b => "0x" ++ (hexDigits b.toNat 16).toUpper

/-- The LLVM opcode of a float operation. -/
def FOp.print : FOp → String
  | .fadd => "fadd"
  | .fsub => "fsub"
  | .fmul => "fmul"
  | .fdiv => "fdiv"

/-- An instruction in LLVM syntax, without its destination. -/
def Inst.print : Inst → String
  | .fbin op ty a b => s!"{op.print} {ty.print} {a.print}, {b.print}"
  | .fneg ty a => s!"fneg {ty.print} {a.print}"

/-- A terminator in LLVM syntax. -/
def Term.print : Term → String
  | .ret ty v => s!"ret {ty.print} {v.print}"

/-- A function in LLVM syntax. -/
def Func.print (f : Func) : String :=
  let params := ", ".intercalate <| f.params.zipIdx.map fun (t, i) => s!"{t.print} %a{i}"
  let blocks := f.blocks.zipIdx.map fun (b, i) =>
    let insts := b.insts.map fun (d, inst) => s!"  %r{d} = {inst.print}\n"
    s!"bb{i}:\n" ++ String.join insts ++ s!"  {b.term.print}\n"
  s!"define {f.retTy.print} @{f.name}({params}) \{\n" ++ "\n".intercalate blocks ++ "}\n"

/-- The name of a function's entry point. -/
def Func.entryName (f : Func) : String := f.name ++ "_entry"

/-- The entry point `void NAME_entry(ptr %args, ptr %ret)`, the one calling convention of Plato's
JIT runtime: it reads each argument's bits from `args`, calls the function, and writes the
result's bits to `ret`. -/
def Func.printEntry (f : Func) : String :=
  let loads := String.join <| f.params.zipIdx.map fun (t, i) =>
    s!"  %p{i} = getelementptr i64, ptr %args, i64 {i}\n  %a{i} = load {t.print}, ptr %p{i}\n"
  let args := ", ".intercalate <| f.params.zipIdx.map fun (t, i) => s!"{t.print} %a{i}"
  s!"define void @{f.entryName}(ptr %args, ptr %ret) \{\n" ++ loads ++
    s!"  %r = call {f.retTy.print} @{f.name}({args})\n  store {f.retTy.print} %r, ptr %ret\n  ret void\n}\n"

/-- The module compiled by the JIT runtime: the function and its entry point. -/
def Func.printModule (f : Func) : String := f.print ++ "\n" ++ f.printEntry

end Plato.LLVM
