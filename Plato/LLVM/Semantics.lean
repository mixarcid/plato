import Plato.LLVM.Syntax
import Plato.Buffer

/-!
The semantics of the LLVM data type: an interpreter that runs one whole block per step, on a
budget of blocks, and gets stuck (`none`) on anything undefined, such as a load outside a
buffer. Memory is one byte array per allocated block, and a pointer is a block and a byte offset. Float instructions compute the float model's operations, so a straight-line function's
meaning reduces by `rfl` to a Base term. `run` is the value returned for some budget.
-/

namespace Plato.LLVM

-- The float model is not executable (rounding is an argmin), so neither is the interpreter.
noncomputable section

/-- A runtime value. A pointer is a memory block and a byte offset into it. -/
inductive Val
  | i1 (b : Bool)
  | i64 (v : UInt64)
  | ptr (blk : Nat) (off : UInt64)
  | f32 (x : F32)
  | f64 (x : F64)

/-- The memory: the bytes of each allocated block. -/
abbrev Mem := Nat → Option ByteArray

/-- The memory whose blocks are the buffers `l`, in order. -/
def Mem.ofList (l : List ByteArray) : Mem := fun k => l[k]?

/-- The registers. -/
abbrev Regs := Nat → Option Val

/-- The interpreter state: the current block, the block execution came from, and the registers. -/
structure State where
  cur : Nat
  prev : Nat
  regs : Regs

/-- The registers with `d` set to `v`. -/
def Regs.set (regs : Regs) (d : Nat) (v : Val) : Regs := fun j => if j = d then some v else regs j

/-- The value of an operand, given the arguments and registers. -/
def Operand.eval (args : List Val) (regs : Regs) : Operand → Option Val
  | .reg n => regs n
  | .arg n => args[n]?
  | .cF64 b => some (.f64 (F64.ofUInt64 b))
  | .cI64 v => some (.i64 v)

/-- A binary float operation on a float format. Written with the arithmetic notation so it is
syntactically the operation in a Base term. -/
def FOp.apply {e m : Nat} : FOp → Flt e m → Flt e m → Flt e m
  | .fadd, x, y => x + y
  | .fsub, x, y => x - y
  | .fmul, x, y => x * y
  | .fdiv, x, y => x / y

/-- A wrapping integer operation, written with the arithmetic notation of `UInt64`. -/
def IOp.apply : IOp → UInt64 → UInt64 → UInt64
  | .add, x, y => x + y
  | .mul, x, y => x * y

/-- The Float64 at byte offset `a` of block `blk`, or `none` unless all eight bytes are inside. -/
def load (mem : Mem) (blk : Nat) (a : UInt64) : Option Val :=
  match mem blk with
  | some b => if a.toNat + 8 ≤ b.size then some (.f64 (b.load F64 a)) else none
  | none => none

/-- The result of an instruction, or `none` on a type mismatch or an out-of-bounds load. -/
def Inst.eval (mem : Mem) (args : List Val) (regs : Regs) : Inst → Option Val
  | .fbin op .f64 a b =>
    match a.eval args regs, b.eval args regs with
    | some (.f64 x), some (.f64 y) => some (.f64 (op.apply x y))
    | _, _ => none
  | .fbin op .f32 a b =>
    match a.eval args regs, b.eval args regs with
    | some (.f32 x), some (.f32 y) => some (.f32 (op.apply x y))
    | _, _ => none
  | .fbin _ _ _ _ => none
  | .fneg .f64 a =>
    match a.eval args regs with
    | some (.f64 x) => some (.f64 (-x))
    | _ => none
  | .fneg .f32 a =>
    match a.eval args regs with
    | some (.f32 x) => some (.f32 (-x))
    | _ => none
  | .fneg _ _ => none
  | .ibin op a b =>
    match a.eval args regs, b.eval args regs with
    | some (.i64 x), some (.i64 y) => some (.i64 (op.apply x y))
    | _, _ => none
  | .icmpUlt a b =>
    match a.eval args regs, b.eval args regs with
    | some (.i64 x), some (.i64 y) => some (.i1 (decide (x < y)))
    | _, _ => none
  | .gep p i =>
    match p.eval args regs, i.eval args regs with
    | some (.ptr b x), some (.i64 y) => some (.ptr b (x + y))
    | _, _ => none
  | .loadF64 p =>
    match p.eval args regs with
    | some (.ptr b x) => load mem b x
    | _ => none

/-- The operand a `phi` takes when coming from block `prev`. -/
def incomingFrom (prev : Nat) : List (Operand × Nat) → Option Operand
  | [] => none
  | (o, b) :: rest => if b = prev then some o else incomingFrom prev rest

/-- The values of a block's `phi`s, all read from the registers on entry. -/
def evalPhis (args : List Val) (prev : Nat) (regs : Regs) : List Phi → Option (List (Nat × Val))
  | [] => some []
  | p :: rest =>
    match (incomingFrom prev p.incoming).bind (·.eval args regs), evalPhis args prev regs rest with
    | some v, some vs => some ((p.dst, v) :: vs)
    | _, _ => none

/-- Writes the `phi` values, first to last. -/
def setAll (regs : Regs) : List (Nat × Val) → Regs
  | [] => regs
  | (d, v) :: rest => setAll (regs.set d v) rest

/-- Runs a block's instructions in order, each writing its register. -/
def runInsts (mem : Mem) (args : List Val) : List (Nat × Inst) → Regs → Option Regs
  | [], regs => some regs
  | (d, i) :: rest, regs =>
    match i.eval mem args regs with
    | some v => runInsts mem args rest (regs.set d v)
    | none => none

/-- What a terminator of block `cur` does with the registers: the next state, or the returned
value. -/
def Term.next (args : List Val) (cur : Nat) (regs : Regs) : Term → Option (State ⊕ Val)
  | .ret _ v => (v.eval args regs).map .inr
  | .br t => some (.inl ⟨t, cur, regs⟩)
  | .condBr c t e =>
    match c.eval args regs with
    | some (.i1 true) => some (.inl ⟨t, cur, regs⟩)
    | some (.i1 false) => some (.inl ⟨e, cur, regs⟩)
    | _ => none

/-- Runs the current block: either the next state, or the returned value. -/
def step (f : Func) (mem : Mem) (args : List Val) (s : State) : Option (State ⊕ Val) :=
  match f.blocks[s.cur]? with
  | none => none
  | some b =>
    match evalPhis args s.prev s.regs b.phis with
    | none => none
    | some vs =>
      match runInsts mem args b.insts (setAll s.regs vs) with
      | none => none
      | some regs => b.term.next args s.cur regs

/-- Runs at most `fuel` blocks; `none` if the function gets stuck or the fuel runs out. -/
def runFor (f : Func) (mem : Mem) (args : List Val) : Nat → State → Option Val
  | 0, _ => none
  | fuel + 1, s =>
    match step f mem args s with
    | some (.inr v) => some v
    | some (.inl s') => runFor f mem args fuel s'
    | none => none

/-- The state at the start of a call: the first block, with no registers set. -/
def initState : State := ⟨0, 0, fun _ => none⟩

/-- Calls `f` on the memory `mem` and `args` with a budget of `fuel` blocks. -/
def call (f : Func) (mem : Mem) (args : List Val) (fuel : Nat) : Option Val :=
  runFor f mem args fuel initState

open Classical in
/-- The value `f` returns on `mem` and `args` for some budget, or `none` if it never returns.
More budget never changes a returned value (`call_det`), so this is the function's meaning. -/
def run (f : Func) (mem : Mem) (args : List Val) : Option Val :=
  if h : ∃ v n, call f mem args n = some v then some (Classical.choose h) else none

end

end Plato.LLVM
