import Plato.LLVM.Syntax

/-!
The printer from the LLVM data type to LLVM text. Registers are named `%r<n>`, arguments `%a<n>`
and blocks `bb<n>`. Float operations carry no fast-math flags.
-/

namespace Plato.LLVM

/-- The LLVM name of a type. -/
def Ty.print : Ty → String
  | .i1 => "i1"
  | .i64 => "i64"
  | .ptr => "ptr"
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
  | .cI64 v => toString v.toNat
  | .cI1 b => if b then "true" else "false"

/-- The LLVM opcode of a float operation. -/
def FOp.print : FOp → String
  | .fadd => "fadd"
  | .fsub => "fsub"
  | .fmul => "fmul"
  | .fdiv => "fdiv"

/-- The LLVM opcode of an integer operation. -/
def IOp.print : IOp → String
  | .add => "add"
  | .mul => "mul"

/-- An instruction in LLVM syntax, without its destination. -/
def Inst.print : Inst → String
  | .fbin op ty a b => s!"{op.print} {ty.print} {a.print}, {b.print}"
  | .fneg ty a => s!"fneg {ty.print} {a.print}"
  | .ibin op a b => s!"{op.print} i64 {a.print}, {b.print}"
  | .icmpUlt a b => s!"icmp ult i64 {a.print}, {b.print}"
  | .fcmpUne ty a b => s!"fcmp une {ty.print} {a.print}, {b.print}"
  | .and1 a b => s!"and i1 {a.print}, {b.print}"
  | .gep p i => s!"getelementptr i8, ptr {p.print}, i64 {i.print}"
  | .loadF64 p => s!"load double, ptr {p.print}, align 1"
  | .storeF64 v p => s!"store double {v.print}, ptr {p.print}, align 1"

/-- A `phi` in LLVM syntax, with its destination. -/
def Phi.print (p : Phi) : String :=
  let inc := ", ".intercalate <| p.incoming.map fun (o, b) => s!"[ {o.print}, %bb{b} ]"
  s!"%r{p.dst} = phi {p.ty.print} {inc}"

/-- A terminator in LLVM syntax. -/
def Term.print : Term → String
  | .ret ty v => s!"ret {ty.print} {v.print}"
  | .retVoid => "ret void"
  | .br b => s!"br label %bb{b}"
  | .condBr c t e => s!"br i1 {c.print}, label %bb{t}, label %bb{e}"

/-- The LLVM name of a function's result type. -/
def Func.retTyName (f : Func) : String := (f.retTy.map Ty.print).getD "void"

/-- A function in LLVM syntax. Pointer parameters are `noalias`: each points to its own buffer. -/
def Func.print (f : Func) : String :=
  let params := ", ".intercalate <| f.params.zipIdx.map fun (t, i) =>
    if t == .ptr then s!"ptr noalias %a{i}" else s!"{t.print} %a{i}"
  let blocks := f.blocks.zipIdx.map fun (b, i) =>
    let phis := b.phis.map fun p => s!"  {p.print}\n"
    let insts := b.insts.map fun (d, inst) => match inst with
      | .storeF64 .. => s!"  {inst.print}\n"
      | _ => s!"  %r{d} = {inst.print}\n"
    s!"bb{i}:\n" ++ String.join phis ++ String.join insts ++ s!"  {b.term.print}\n"
  s!"define {f.retTyName} @{f.name}({params}) \{\n" ++ "\n".intercalate blocks ++ "}\n"

/-- The name of a function's entry point. -/
def Func.entryName (f : Func) : String := f.name ++ "_entry"

/-- The entry point `void NAME_entry(ptr %args, ptr %ret, ptr %bufs)`, the one calling convention
of Plato's JIT runtime: it reads each scalar argument's bits from `args`, in order, and each
pointer argument from `bufs`, in order, calls the function, and writes the result's bits, if any,
to `ret`; an `i1` result is zero-extended to 64 bits. -/
def Func.printEntry (f : Func) : String :=
  let (loads, _, _) := f.params.zipIdx.foldl (init := ("", 0, 0)) fun (acc, ns, nb) (t, i) =>
    if t == .ptr then
      (acc ++ s!"  %p{i} = getelementptr ptr, ptr %bufs, i64 {nb}\n  %a{i} = load ptr, ptr %p{i}\n", ns, nb + 1)
    else
      (acc ++ s!"  %p{i} = getelementptr i64, ptr %args, i64 {ns}\n  %a{i} = load {t.print}, ptr %p{i}\n", ns + 1, nb)
  let args := ", ".intercalate <| f.params.zipIdx.map fun (t, i) => s!"{t.print} %a{i}"
  let callRet := match f.retTy with
    | some .i1 => s!"  %r = call i1 @{f.name}({args})\n  %z = zext i1 %r to i64\n  store i64 %z, ptr %ret\n"
    | some t => s!"  %r = call {t.print} @{f.name}({args})\n  store {t.print} %r, ptr %ret\n"
    | none => s!"  call void @{f.name}({args})\n"
  s!"define void @{f.entryName}(ptr %args, ptr %ret, ptr %bufs) \{\n" ++ loads ++ callRet ++ "  ret void\n}\n"

/-- The module compiled by the JIT runtime: the function and its entry point. -/
def Func.printModule (f : Func) : String := f.print ++ "\n" ++ f.printEntry

end Plato.LLVM
