import Plato.Float

/-!
The LLVM data type: a function is a list of basic blocks, each with `phi`s, SSA instructions and
a terminator. It covers only the instructions Plato emits. See "The LLVM side" in
`docs/SPEC.md`.
-/

namespace Plato.LLVM

/-- A value type. -/
inductive Ty
  | i1
  | i64
  | ptr
  | f32
  | f64
  deriving Inhabited, DecidableEq, Repr, Lean.ToExpr

/-- An instruction operand: a register, a function argument, or a constant. A Float64 constant is
given by its bit pattern. -/
inductive Operand
  | reg (n : Nat)
  | arg (n : Nat)
  | cF64 (bits : UInt64)
  | cI64 (v : UInt64)
  | cI1 (b : Bool)
  deriving Inhabited, DecidableEq, Repr, Lean.ToExpr

/-- A binary float operation. -/
inductive FOp
  | fadd
  | fsub
  | fmul
  | fdiv
  deriving Inhabited, DecidableEq, Repr, Lean.ToExpr

/-- A binary integer operation on `i64`, wrapping (no `nsw` or `nuw` flags). -/
inductive IOp
  | add
  | mul
  deriving Inhabited, DecidableEq, Repr, Lean.ToExpr

/-- An instruction; it defines one register. -/
inductive Inst
  /-- A binary float operation on two operands of type `ty`. -/
  | fbin (op : FOp) (ty : Ty) (a b : Operand)
  /-- Float negation, a sign-bit flip. -/
  | fneg (ty : Ty) (a : Operand)
  /-- A wrapping binary operation on `i64`. -/
  | ibin (op : IOp) (a b : Operand)
  /-- `icmp ult` on `i64`: unsigned less-than, an `i1`. -/
  | icmpUlt (a b : Operand)
  /-- `fcmp une` on two floats of type `ty`: unordered or not equal, an `i1`. -/
  | fcmpUne (ty : Ty) (a b : Operand)
  /-- `and i1`. -/
  | and1 (a b : Operand)
  /-- `getelementptr i8, ptr base, i64 idx`, without `inbounds`: the pointer moved by `idx` bytes. -/
  | gep (base idx : Operand)
  /-- `load double, ptr p`. -/
  | loadF64 (p : Operand)
  /-- `store double v, ptr p`; it defines no register. -/
  | storeF64 (v p : Operand)
  deriving Inhabited, DecidableEq, Repr, Lean.ToExpr

/-- A block terminator. -/
inductive Term
  /-- Returns a value from the function. -/
  | ret (ty : Ty) (v : Operand)
  /-- Returns from a function without a result. -/
  | retVoid
  /-- Jumps to a block. -/
  | br (b : Nat)
  /-- Jumps to `t` if the `i1` operand is true, else to `e`. -/
  | condBr (c : Operand) (t e : Nat)
  deriving Inhabited, DecidableEq, Repr, Lean.ToExpr

/-- A `phi`: the register it defines, its type, and for each predecessor block the operand it
takes when coming from there. -/
structure Phi where
  dst : Nat
  ty : Ty
  incoming : List (Operand × Nat)
  deriving Inhabited, Repr, Lean.ToExpr

/-- A basic block: `phi`s, then instructions, each paired with the register it defines, then a
terminator. -/
structure Block where
  phis : List Phi := []
  insts : List (Nat × Inst)
  term : Term
  deriving Inhabited, Repr, Lean.ToExpr

/-- A function. Execution starts at the first block. A `void` function has no result type. -/
structure Func where
  name : String
  params : List Ty
  retTy : Option Ty
  blocks : List Block
  deriving Repr, Lean.ToExpr

end Plato.LLVM
