import Plato.Float

/-!
The LLVM data type: a function is a list of basic blocks of SSA instructions, each block ending
in a terminator. It covers only the instructions Plato emits. See "The LLVM side" in
`docs/SPEC.md`.
-/

namespace Plato.LLVM

/-- A value type. -/
inductive Ty
  | f32
  | f64
  deriving DecidableEq, Repr, Lean.ToExpr

/-- An instruction operand: a register, a function argument, or a Float64 constant given by its
bit pattern. -/
inductive Operand
  | reg (n : Nat)
  | arg (n : Nat)
  | cF64 (bits : UInt64)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- A binary float operation. -/
inductive FOp
  | fadd
  | fsub
  | fmul
  | fdiv
  deriving DecidableEq, Repr, Lean.ToExpr

/-- An instruction; it defines one register. -/
inductive Inst
  /-- A binary float operation on two operands of type `ty`. -/
  | fbin (op : FOp) (ty : Ty) (a b : Operand)
  /-- Float negation, a sign-bit flip. -/
  | fneg (ty : Ty) (a : Operand)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- A block terminator. -/
inductive Term
  /-- Returns a value from the function. -/
  | ret (ty : Ty) (v : Operand)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- A basic block: instructions, each paired with the register it defines, then a terminator. -/
structure Block where
  insts : List (Nat × Inst)
  term : Term
  deriving Repr, Lean.ToExpr

/-- A function. Execution starts at the first block. -/
structure Func where
  name : String
  params : List Ty
  retTy : Ty
  blocks : List Block
  deriving Repr, Lean.ToExpr

end Plato.LLVM
