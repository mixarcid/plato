import Plato.LLVM.Syntax
import Plato.Buffer

/-!
The semantics of the LLVM data type: an interpreter that runs one whole block per step, on a
budget of blocks, and gets stuck (`none`) on anything undefined, such as a load outside a
buffer. Memory is a list of byte arrays, one per block, and a pointer is a block and a byte
offset. Float instructions compute the float model's operations and a store writes with
`ByteArray.store`, so a straight-line function's meaning reduces by `rfl` to a Base term. `run`
is the result and final memory for some budget.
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

/-- The memory: the bytes of each block, in order. A list, so that a store into a list of
symbolic buffers reduces by `rfl`. -/
abbrev Mem := List ByteArray

/-- The registers. -/
abbrev Regs := Nat → Option Val

/-- The interpreter state: the current block, the block execution came from, the registers and
the memory. -/
structure State where
  cur : Nat
  prev : Nat
  regs : Regs
  mem : Mem

/-- What a call ends with: the returned value, if any, and the final memory. -/
abbrev Result := Option Val × Mem

/-- The registers with `d` set to `v`. -/
def Regs.set (regs : Regs) (d : Nat) (v : Val) : Regs := fun j => if j = d then some v else regs j

/-- The value of an operand, given the arguments and registers. -/
def Operand.eval (args : List Val) (regs : Regs) : Operand → Option Val
  | .reg n => regs n
  | .arg n => args[n]?
  | .cF64 b => some (.f64 (F64.ofUInt64 b))
  | .cI64 v => some (.i64 v)
  | .cI1 b => some (.i1 b)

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
  match mem[blk]? with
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
  | .fcmpUne .f64 a b =>
    match a.eval args regs, b.eval args regs with
    | some (.f64 x), some (.f64 y) => some (.i1 (Flt.une x y))
    | _, _ => none
  | .fcmpUne _ _ _ => none
  | .and1 a b =>
    match a.eval args regs, b.eval args regs with
    | some (.i1 x), some (.i1 y) => some (.i1 (x && y))
    | _, _ => none
  | .gep p i =>
    match p.eval args regs, i.eval args regs with
    | some (.ptr b x), some (.i64 y) => some (.ptr b (x + y))
    | _, _ => none
  | .loadF64 p =>
    match p.eval args regs with
    | some (.ptr b x) => load mem b x
    | _ => none
  | .storeF64 _ _ => none

/-- The memory after `store double v, ptr p`, or `none` unless `v` is a Float64 and all eight
bytes are inside the pointer's block. -/
def storeF64 (mem : Mem) (args : List Val) (regs : Regs) (v p : Operand) : Option Mem :=
  match v.eval args regs, p.eval args regs with
  | some (.f64 x), some (.ptr blk a) =>
    match mem[blk]? with
    | some b => if a.toNat + 8 ≤ b.size then some (mem.set blk (b.store a x)) else none
    | none => none
  | _, _ => none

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

/-- Runs a block's instructions in order: a store writes the memory, any other instruction its
register. -/
def runInsts (args : List Val) : List (Nat × Inst) → Regs → Mem → Option (Regs × Mem)
  | [], regs, mem => some (regs, mem)
  | (d, i) :: rest, regs, mem =>
    match i with
    | .storeF64 v p =>
      match storeF64 mem args regs v p with
      | some mem' => runInsts args rest regs mem'
      | none => none
    | _ =>
      match i.eval mem args regs with
      | some v => runInsts args rest (regs.set d v) mem
      | none => none

/-- What a terminator of block `cur` does with the registers and memory: the next state, or the
call's result. -/
def Term.next (args : List Val) (cur : Nat) (regs : Regs) (mem : Mem) : Term → Option (State ⊕ Result)
  | .ret _ v => (v.eval args regs).map fun x => .inr (some x, mem)
  | .retVoid => some (.inr (none, mem))
  | .br t => some (.inl ⟨t, cur, regs, mem⟩)
  | .condBr c t e =>
    match c.eval args regs with
    | some (.i1 true) => some (.inl ⟨t, cur, regs, mem⟩)
    | some (.i1 false) => some (.inl ⟨e, cur, regs, mem⟩)
    | _ => none

/-- Runs the current block: either the next state, or the call's result. -/
def step (f : Func) (args : List Val) (s : State) : Option (State ⊕ Result) :=
  match f.blocks[s.cur]? with
  | none => none
  | some b =>
    match evalPhis args s.prev s.regs b.phis with
    | none => none
    | some vs =>
      match runInsts args b.insts (setAll s.regs vs) s.mem with
      | none => none
      | some (regs, mem) => b.term.next args s.cur regs mem

/-- Runs at most `fuel` blocks; `none` if the function gets stuck or the fuel runs out. -/
def runFor (f : Func) (args : List Val) : Nat → State → Option Result
  | 0, _ => none
  | fuel + 1, s =>
    match step f args s with
    | some (.inr r) => some r
    | some (.inl s') => runFor f args fuel s'
    | none => none

/-- The state at the start of a call on memory `mem`: the first block, with no registers set. -/
def initState (mem : Mem) : State := ⟨0, 0, fun _ => none, mem⟩

/-- Calls `f` on the memory `mem` and `args` with a budget of `fuel` blocks. -/
def call (f : Func) (mem : Mem) (args : List Val) (fuel : Nat) : Option Result :=
  runFor f args fuel (initState mem)

open Classical in
/-- The result and final memory of `f` on `mem` and `args` for some budget, or `none` if it
never returns. More budget never changes a result (`call_det`), so this is the function's
meaning. -/
def run (f : Func) (mem : Mem) (args : List Val) : Option Result :=
  if h : ∃ r n, call f mem args n = some r then some (Classical.choose h) else none

end

end Plato.LLVM
