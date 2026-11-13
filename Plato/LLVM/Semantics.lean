import Plato.LLVM.Syntax

/-!
The semantics of the LLVM data type: an interpreter that runs one whole block per step, on a
budget of blocks, and gets stuck (`none`) on anything undefined. Float instructions compute the
float model's operations, so a straight-line function's meaning reduces by `rfl` to a Base term.
-/

namespace Plato.LLVM

-- The float model is not executable (rounding is an argmin), so neither is the interpreter.
noncomputable section

/-- A runtime value. -/
inductive Val
  | f32 (x : F32)
  | f64 (x : F64)

/-- The interpreter state: the current block and the registers. -/
structure State where
  cur : Nat
  regs : Nat → Option Val

/-- The value of an operand, given the arguments and registers. -/
def Operand.eval (args : List Val) (regs : Nat → Option Val) : Operand → Option Val
  | .reg n => regs n
  | .arg n => args[n]?
  | .cF64 b => some (.f64 (F64.ofUInt64 b))

/-- A binary float operation on a float format. Written with the arithmetic notation so it is
syntactically the operation in a Base term. -/
def FOp.apply {e m : Nat} : FOp → Flt e m → Flt e m → Flt e m
  | .fadd, x, y => x + y
  | .fsub, x, y => x - y
  | .fmul, x, y => x * y
  | .fdiv, x, y => x / y

/-- The result of an instruction, or `none` on a type mismatch. -/
def Inst.eval (args : List Val) (regs : Nat → Option Val) : Inst → Option Val
  | .fbin op .f64 a b =>
    match a.eval args regs, b.eval args regs with
    | some (.f64 x), some (.f64 y) => some (.f64 (op.apply x y))
    | _, _ => none
  | .fbin op .f32 a b =>
    match a.eval args regs, b.eval args regs with
    | some (.f32 x), some (.f32 y) => some (.f32 (op.apply x y))
    | _, _ => none
  | .fneg .f64 a =>
    match a.eval args regs with
    | some (.f64 x) => some (.f64 (-x))
    | _ => none
  | .fneg .f32 a =>
    match a.eval args regs with
    | some (.f32 x) => some (.f32 (-x))
    | _ => none

/-- Runs a block's instructions in order, each writing its register. -/
def runInsts (args : List Val) : List (Nat × Inst) → (Nat → Option Val) → Option (Nat → Option Val)
  | [], regs => some regs
  | (d, i) :: rest, regs =>
    match i.eval args regs with
    | some v => runInsts args rest fun j => if j = d then some v else regs j
    | none => none

/-- Runs the current block: either the next state, or the returned value. -/
def step (f : Func) (args : List Val) (s : State) : Option (State ⊕ Val) :=
  match f.blocks[s.cur]? with
  | none => none
  | some b =>
    match runInsts args b.insts s.regs with
    | none => none
    | some regs =>
      match b.term with
      | .ret _ v => (v.eval args regs).map .inr

/-- Runs at most `fuel` blocks; `none` if the function gets stuck or the fuel runs out. -/
def runFor (f : Func) (args : List Val) : Nat → State → Option Val
  | 0, _ => none
  | fuel + 1, s =>
    match step f args s with
    | some (.inr v) => some v
    | some (.inl s') => runFor f args fuel s'
    | none => none

/-- Calls `f` on `args` with a budget of `fuel` blocks. -/
def call (f : Func) (args : List Val) (fuel : Nat) : Option Val :=
  runFor f args fuel ⟨0, fun _ => none⟩

end

end Plato.LLVM
