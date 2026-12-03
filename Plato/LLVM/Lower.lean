import Plato.Session
import Plato.ToU64
import Plato.ToMem
import Plato.Fuse
import Plato.LLVM.Exec
import Plato.LLVM.Print
import PlatoRuntime

/-!
The translator from Base to LLVM, `plato_lower NAME := PREV as "symbol"`, and `plato_native`,
which makes a lowered stage callable through the JIT runtime.

The body of `PREV` starts with *wrapper* `let`s, which prepare the arguments in ordinary Lean,
such as the `UInt64` size `N.toUInt64`. A Base term follows: `let`s of scalar operations and
loads from the arrays' buffers, ending in a value or a `Loop.rangeU64`, whose body has the same
shape. The translator emits one LLVM function for the Base term. Its parameters are the scalar
inputs, the scalar wrapper `let`s, and one pointer per array input, whose buffer is a memory
block of its own.

Each loop header carries, as `phi`s, every value that its body or its continuation reads. A block
therefore reads only registers set since the last header, and the kernel checks each block by
running the semantics on symbolic values. `exec_loop` covers each loop, and `discharge_bounds`
proves each load inside its buffer.

The translator runs twice over the term. The first pass emits the function `NAME.llvm`. The
second pass repeats the same steps and builds the proof `NAME.eq : PREV = NAME`.
-/

namespace Plato.LLVM

open Lean Meta Elab Command

/-- The Float64 result of a call, or `0` bits if it got stuck. -/
def resultF64 : Option Result → F64
  | some (some (.f64 x), _) => x
  | _ => ⟨0⟩

/-- The counter, read as a natural number, is at least the value of the loop's lower bound. -/
theorem le_toNat_of {lo i : UInt64} {a : ℕ} (h : lo ≤ i) (ha : a = lo.toNat) : a ≤ i.toNat :=
  ha ▸ UInt64.le_iff_toNat_le.mp h

/-- The counter, read as a natural number, is below the value of the loop's upper bound. -/
theorem lt_toNat_of {i hi : UInt64} {b : ℕ} (h : i < hi) (hb : b = hi.toNat) : i.toNat < b :=
  hb ▸ UInt64.lt_iff_toNat_lt.mp h

/-- A load's bound, from the bound on its address's natural-number value. -/
theorem load_bound {A : UInt64} {a : ℕ} {m : ByteArray} (ha : a = A.toNat) (h : a + 8 ≤ m.size) :
    A.toNat + 8 ≤ m.size :=
  ha ▸ h

/-- An access's bound in a written buffer `m`, from the bound on its address's natural-number value
and the buffer's size `n`. -/
theorem store_bound {A : UInt64} {a n : ℕ} {m : ByteArray} (ha : a = A.toNat) (h : a + 8 ≤ n)
    (hs : m.size = n) : A.toNat + 8 ≤ m.size :=
  ha ▸ hs ▸ h

/-- The Boolean result of a call, or `false` if it got stuck. -/
def resultI1 : Option Result → Bool
  | some (some (.i1 b), _) => b
  | _ => false

/-- Block `k` of a call's final memory, or the empty buffer if it got stuck. -/
def resultBuf (k : Nat) : Option Result → ByteArray
  | some (_, m) => m.getD k ByteArray.empty
  | none => ByteArray.empty

/-! Terms for the proofs, built directly so nothing is elaborated or unified. -/

/-- `Val`. -/
def valT : Expr := mkConst ``Val

/-- `Option Val`. -/
def optValT : Expr := mkApp (mkConst ``Option [0]) valT

/-- `State`. -/
def stateT : Expr := mkConst ``State

/-- `Nat × Val`, an entry of the `phi` values. -/
def entryT : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) valT

/-- `List (Nat × Val)`, the type of `phi` values. -/
def assignT : Expr := mkApp (mkConst ``List [0]) entryT

/-- `some v : Option ty`, for `ty : Type`. -/
def someE (ty v : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) ty v

/-- `Option ty`, for `ty : Type`. -/
def optE (ty : Expr) : Expr := mkApp (mkConst ``Option [0]) ty

/-- `p`, checked by the kernel against `ty`. -/
def hint (p ty : Expr) : Expr := mkApp2 (mkConst ``id [0]) ty p

/-- The proof by `rfl` of an equation `@Eq.{u} T a b`, checked by the kernel. -/
def rflFor (eq : Expr) : MetaM Expr := do
  let .const ``Eq [u] := eq.getAppFn | throwError "plato_lower: not an equation:{indentExpr eq}"
  let #[t, a, _] := eq.getAppArgs | throwError "plato_lower: not an equation:{indentExpr eq}"
  return hint (mkApp2 (mkConst ``Eq.refl [u]) t a) eq

/-- `a = b`, in a type `t : Type`. -/
def eqE (t a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) t a b

/-- `Mem`. -/
def memT : Expr := mkConst ``Mem

/-- `Result`, what a call ends with. -/
def resultT : Expr := mkApp2 (mkConst ``Prod [0, 0]) optValT memT

/-- `⟨cur, prev, regs, mem⟩`. -/
def mkState (cur prev : Nat) (regs mem : Expr) : Expr :=
  mkApp4 (mkConst ``State.mk) (mkNatLit cur) (mkNatLit prev) regs mem

/-- `regs.set d v`. -/
def setE (regs : Expr) (d : Nat) (v : Expr) : Expr := mkApp3 (mkConst ``Regs.set) regs (mkNatLit d) v

/-- The `Val` holding a term of LLVM type `ty`. -/
def mkVal (ty : Ty) (e : Expr) : Expr :=
  match ty with
  | .f64 => mkApp (mkConst ``Val.f64) e
  | .i64 => mkApp (mkConst ``Val.i64) e
  | .ptr => mkApp2 (mkConst ``Val.ptr) (mkNatLit 0) e
  | .i1 => mkApp (mkConst ``Val.i1) e
  | .f32 => mkApp (mkConst ``Val.f32) e

/-- `State ⊕ Result`, what a step returns. -/
def stepResT : Expr := mkApp2 (mkConst ``Sum [0, 0]) stateT resultT

/-- `.inl t : State ⊕ Result`. -/
def inlE (t : Expr) : Expr := mkApp3 (mkConst ``Sum.inl [0, 0]) stateT resultT t

/-- `.inr r : State ⊕ Result`. -/
def inrE (r : Expr) : Expr := mkApp3 (mkConst ``Sum.inr [0, 0]) stateT resultT r

/-- The result `(v?, mem) : Result`. -/
def resultE (v? mem : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) optValT memT v? mem

/-- `mem[blk]?`. -/
def memAtE (mem : Expr) (blk : Nat) : MetaM Expr := mkAppM ``GetElem?.getElem? #[mem, mkNatLit blk]

/-- `Exec f args s t`. -/
def execE (f args s t : Expr) : Expr := mkAppN (mkConst ``Exec) #[f, args, s, t]

/-- `evalPhis args prev regs phis = some vs`. -/
def phisEqE (args : Expr) (prev : Nat) (regs phis vs : Expr) : Expr :=
  eqE (optE assignT) (mkApp4 (mkConst ``evalPhis) args (mkNatLit prev) regs phis) (someE assignT vs)

/-- The LLVM type of a Base term's type. -/
def tyOf (t : Expr) : MetaM Ty := do
  if ← isDefEq t (mkConst ``F64) then return .f64
  if ← isDefEq t (mkConst ``UInt64) then return .i64
  if ← isDefEq t (mkConst ``Bool) then return .i1
  throwError "plato_lower: no LLVM type for{indentExpr t}"

/-- Whether a Base type has an LLVM type. -/
def hasLLVMTy (t : Expr) : MetaM Bool := return (← observing? (tyOf t)).isSome

/-- `2 ^ 64`. -/
def twoPow64 : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]

/-! The translator. -/

/-- The proof pass's call: the function, the initial memory and the arguments. -/
structure ProofEnv where
  f : Expr
  mem : Expr
  args : Expr

/-- An array input: the variable, its buffer, its memory block and its argument index. -/
structure Buf where
  x : Expr
  buf : Expr
  blk : Nat
  arg : Nat
  deriving Inhabited

/-- A written buffer: its initial value, memory block and argument index. -/
structure Out where
  init : Expr
  blk : Nat
  arg : Nat
  deriving Inhabited

/-- What the translator reads. -/
structure Ctx where
  /-- The Base terms passed as arguments, with their operands. -/
  argOps : Array (Expr × Operand)
  /-- Each array input, with its buffer, memory block and argument index. -/
  bufs : Array Buf
  /-- The written buffers, the blocks after the inputs'. -/
  outs : Array Out := #[]
  /-- `UInt64` terms `A` with a natural-number value `a` and a proof of `a = A.toNat`. -/
  natVals : Array (Expr × Expr × Expr)
  /-- Proof pass only: the call. -/
  env : Option ProofEnv := none
  /-- Proof pass only: the goal of the whole function. -/
  topGoal : Expr := default
  /-- Proof pass only: the first pass's blocks. -/
  blocks : Array Block := #[]
  /-- Proof pass only: the first pass's loop latches. -/
  latches : Array Nat := #[]

/-- A loop being translated. -/
structure LoopInfo where
  /-- The header, body and exit blocks, and the block before the loop. -/
  H : Nat
  B : Nat
  X : Nat
  P : Nat
  /-- For each buffer component of the state, kept in memory rather than in a register, the
  written buffer it is; and the written buffers' values before the loop. -/
  bufKs : Array Nat := #[]
  outerOuts : Array Expr := #[]
  /-- The counter and comparison registers, and a register and type for each scalar component of
  the state. -/
  ri : Nat
  rc : Nat
  stRegs : Array (Nat × Ty)
  /-- The carried values: the Base term, its `phi` register, its operand before the loop, and
  its type. -/
  carried : Array (Expr × Nat × Operand × Ty)
  /-- The operands of the bounds and of the initial state's scalar components. -/
  oLo : Operand
  oInits : Array Operand
  oHi : Operand
  /-- The counter and state variables of the body. -/
  counter : Expr
  state : Expr
  /-- Proof pass: the proof, made at the latch, that the new state's buffer components have
  their buffers' initial sizes. -/
  stepSizes : Expr := default
  /-- Proof pass: the loop's `asg`, its body, the body's start state, and the latch goal. -/
  asg : Expr := default
  body : Expr := default
  start : Expr := default
  goal : Expr := default
  deriving Inhabited

/-- What happens to a region's value: it is returned, or it is the new state at the latch of
loop `k`. -/
inductive Cont where
  | ret
  | latch (k : Nat)

/-- The translator's state. -/
structure LState where
  blocks : Array Block := #[]
  /-- The block being emitted, the block it was entered from, and its instructions. -/
  cur : Nat := 0
  prev : Nat := 0
  insts : Array (Nat × Inst) := #[]
  nextReg : Nat := 0
  /-- Base terms held in registers set since the last header, with their types. -/
  known : Array (Expr × Nat × Ty) := #[]
  loops : Array LoopInfo := #[]
  latches : Array Nat := #[]
  /-- Proof pass: each instruction's value and the proof of its evaluation. -/
  vals : Array Expr := #[]
  pfs : Array Expr := #[]
  /-- Each written buffer's current value. -/
  curOuts : Array Expr := #[]
  /-- Proof pass: values of written buffers, each with a proof that it has its buffer's initial
  size: loop states, by hypothesis, and loop results, by `rangeU64_inv`. -/
  sizeHyps : Array (Expr × Expr) := #[]
  /-- When the region returns: the call's result `(v?, mem)`, and for each buffer component of
  the returned value, the written buffer holding it. -/
  retE : Expr := default
  retOuts : Array Nat := #[]
  /-- Proof pass: the registers and memory on entry to the current block, the memory after the
  instructions emitted so far, the region's start state, and a proof of
  `Exec start ⟨cur, prev, curRegs, curMem⟩`. -/
  curRegs : Expr := default
  curMem : Expr := default
  memNow : Expr := default
  start : Expr := default
  pre : Expr := default

/-- The translator's monad. -/
abbrev LowerM := ReaderT Ctx (StateT LState Term.TermElabM)

/-- The proof environment, in the proof pass. -/
def proofEnv? : LowerM (Option ProofEnv) := return (← read).env

/-- A fresh register. -/
def newReg : LowerM Nat := modifyGet fun s => (s.nextReg, { s with nextReg := s.nextReg + 1 })

/-- A fresh block, finished later. -/
def newBlock : LowerM Nat :=
  modifyGet fun s => (s.blocks.size, { s with blocks := s.blocks.push { insts := [], term := .br 0 } })

/-- The registers after the instructions emitted so far in the current block. -/
def regsNow : LowerM Expr := do
  let s ← get
  let mut regs := s.curRegs
  for k in [0:s.vals.size] do
    if let (_, .storeF64 ..) := s.insts[k]! then continue
    regs := setE regs s.insts[k]!.1 s.vals[k]!
  return regs

/-- The memory: the input buffers, then the written buffers holding `cur`. -/
def memWith (cur : Array Expr) : LowerM Expr := do
  let ins := (← read).bufs.toList.map (·.buf)
  mkListLit (mkConst ``ByteArray) (ins ++ cur.toList)

/-- `p₁ ∧ … ∧ pₙ`, or `True`. -/
def mkConj : List Expr → Expr
  | [] => mkConst ``True
  | [p] => p
  | p :: ps => mkApp2 (mkConst ``And) p (mkConj ps)

/-- The proof of `mkConj ps` from proofs of each. -/
def conjIntro : List (Expr × Expr) → Expr
  | [] => mkConst ``True.intro
  | [(_, h)] => h
  | (p, h) :: rest => mkApp4 (mkConst ``And.intro) p (mkConj (rest.map (·.1))) h (conjIntro rest)

/-- Proofs of each of `ps` from a proof `h` of `mkConj ps`. -/
def conjProjs (h : Expr) : List Expr → List Expr
  | [] => []
  | [_] => [h]
  | p :: ps =>
    mkApp3 (mkConst ``And.left) p (mkConj ps) h :: conjProjs (mkApp3 (mkConst ``And.right) p (mkConj ps) h) ps

/-- Starts a block's proof state with registers `regs` and memory `mem`. -/
def enterMem (regs mem : Expr) : LowerM Unit :=
  modify fun s => { s with curRegs := regs, curMem := mem, memNow := mem }

/-- Emits `i` into a fresh register holding `val`, recording the Base term `e` it computes. In the
proof pass, `pf` proves its evaluation from the registers before it. -/
def emit (i : Inst) (ty : Ty) (e : Option Expr) (val : Expr) (pf : Expr → LowerM Expr) :
    LowerM Operand := do
  let r ← newReg
  if (← proofEnv?).isSome then
    let p ← pf (← regsNow)
    modify fun s => { s with vals := s.vals.push val, pfs := s.pfs.push p }
  modify fun s => { s with insts := s.insts.push (r, i) }
  if let some e := e then modify fun s => { s with known := s.known.push (e, r, ty) }
  return .reg r

/-- The proof by `rfl` that `i` evaluates to `val` from `regs`. -/
def evalRfl (i : Inst) (val regs : Expr) : LowerM Expr := do
  let some env ← proofEnv? | return default
  rflFor (eqE optValT (mkApp4 (mkConst ``Inst.eval) (← get).memNow env.args regs (toExpr i)) (someE valT val))

/-- `proveBound` in the local context without the hypotheses about the LLVM execution, which
are large and say nothing about bounds. -/
def proveBoundLocal (goal : Expr) : LowerM Expr := do
  let lctx ← getLCtx
  let llvm (e : Expr) := (e.find? fun t => t.isConst && (`Plato.LLVM).isPrefixOf t.constName!).isSome
  let mut lctx' := lctx
  for d in lctx do
    if !d.isImplementationDetail && (← isProp d.type) && llvm (← instantiateMVars d.type) then
      lctx' := lctx'.erase d.fvarId
  withLCtx lctx' (← getLocalInstances) (proveBound goal)

/-- The natural-number value `a` of a `UInt64` term `A` with a proof of `a = A.toNat`. Sums and
products are proven below `2 ^ 64`; other terms are their own `toNat`. -/
partial def natOfU64 (e : Expr) : LowerM (Expr × Expr) := do
  if let some (_, a, p) := (← read).natVals.find? (·.1 == e) then return (a, p)
  let toNat := mkApp (mkConst ``UInt64.toNat) e
  let self : LowerM (Expr × Expr) := return (toNat, ← rflFor (eqE (mkConst ``Nat) toNat toNat))
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) =>
    let some k := n.rawNatLit? | self
    return (mkNatLit k, ← rflFor (eqE (mkConst ``Nat) (mkNatLit k) toNat))
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    let isAdd := e.isAppOf ``HAdd.hAdd
    let (x, px) ← natOfU64 a
    let (y, py) ← natOfU64 b
    let v ← mkAppM (if isAdd then ``HAdd.hAdd else ``HMul.hMul) #[x, y]
    let h ← proveBoundLocal (← mkAppM ``LT.lt #[v, ← twoPow64])
    return (v, ← mkAppM (if isAdd then ``add_eq_toNat else ``mul_eq_toNat) #[px, py, h])
  | _ => self

/-- The proof that a load at `A` is inside the buffer `mem`. -/
def loadBound (mem A : Expr) : LowerM Expr := do
  let (a, pa) ← natOfU64 A
  let h ← proveBoundLocal (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[a, mkNatLit 8],
    mkApp (mkConst ``ByteArray.size) mem])
  return mkAppN (mkConst ``load_bound) #[A, a, mem, pa, h]

/-- `a = b` on natural numbers by transitivity through `m`. -/
def natTrans (a m b p q : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [1]) (mkConst ``Nat) a m b p q

/-- Reduces projections of tuples through `let`s: `(let x := v; (a, b)).2` is `b[x := v]`. -/
partial def projReduce (e : Expr) : Expr :=
  match e with
  | .mdata _ b => projReduce b
  | .letE _ _ v b _ => projReduce (b.instantiate1 v)
  | _ =>
    let fst := e.isAppOfArity ``Prod.fst 3
    if fst || e.isAppOfArity ``Prod.snd 3 then
      let x := projReduce e.appArg!
      if x.isAppOfArity ``Prod.mk 4 then projReduce (x.getArg! (if fst then 2 else 3))
      else mkApp e.appFn! x
    else e

/-- `x.1` or `x.2`, with the type arguments read off `x`'s type, as `canonProj` writes them. -/
def mkProj (fst : Bool) (x : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType x)
  let .const ``Prod us := ty.getAppFn | throwError "plato_lower: not a pair:{indentExpr x}"
  return mkApp3 (.const (if fst then ``Prod.fst else ``Prod.snd) us) (ty.getArg! 0) (ty.getArg! 1) x

/-- `projReduce` at every projection of `e`. -/
partial def reduceProjs (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``Prod.fst 3 || t.isAppOfArity ``Prod.snd 3 then
      let t' := projReduce t
      if t' == t then none else some (reduceProjs t')
    else none

/-- The leaves of a loop state `s`: its components through nested pairs, each with its LLVM type,
or `none` for a written buffer. -/
partial def stateLeaves (s : Expr) : MetaM (Array (Expr × Option Ty)) := do
  let ty ← whnfR (← inferType s)
  if ty.isConstOf ``ByteArray then return #[(s, none)]
  if ty.isAppOfArity ``Prod 2 then
    return (← stateLeaves (← mkProj true s)) ++ (← stateLeaves (← mkProj false s))
  return #[(s, some (← tyOf ty))]

/-- The buffer leaves of a loop state. -/
def bufLeaves (s : Expr) : MetaM (Array Expr) :=
  return (← stateLeaves s).filterMap fun (l, t?) => if t?.isNone then some l else none

/-- Proof pass: the proof that `b`, a value of the written buffer starting as `I`, has the size of
`I`. A value with a recorded proof has it; a store keeps the size. -/
partial def sizeProof (I b : Expr) : LowerM Expr := do
  let size (t : Expr) := mkApp (mkConst ``ByteArray.size) t
  let b := projReduce b
  if b == I then return mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (size I)
  if let some (_, h) := (← get).sizeHyps.find? (·.1 == b) then return h
  match b with
  | .letE _ _ v body _ => sizeProof I (body.instantiate1 v)
  | .mdata _ e => sizeProof I e
  | _ =>
    if b.isAppOfArity ``ByteArray.store 5 then
      let #[α, inst, b', A, x] := b.getAppArgs | unreachable!
      let p := mkApp5 (mkConst ``ByteArray.size_store) α inst b' A x
      return natTrans (size b) (size b') (size I) p (← sizeProof I b')
    throwError "plato_lower: no proof of the size of the written buffer's value:{indentExpr b}"

/-- The buffer `b` of a load or store: its memory block and argument index, and in the proof pass
the proof that eight bytes at `A` are inside it. An input is read through its variable; a
written buffer is accessed only in its current value. -/
def bufAccess (b A : Expr) : LowerM (Nat × Nat × Expr) := do
  if let some x := b.getAppArgs[2]? then
    if let some buf := (← read).bufs.find? (·.x == x) then
      if b == buf.buf then
        let pf ← if (← proofEnv?).isSome then loadBound buf.buf A else pure default
        return (buf.blk, buf.arg, pf)
  let some k := (← get).curOuts.idxOf? b
    | throwError "plato_lower: not an input or the current value of a written buffer:{indentExpr b}\ncurrent:{(← get).curOuts}"
  let o := (← read).outs[k]!
  if (← proofEnv?).isNone then return (o.blk, o.arg, default)
  let (a, pa) ← natOfU64 A
  let n := mkApp (mkConst ``ByteArray.size) o.init
  let h ← proveBoundLocal (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[a, mkNatLit 8], n])
  return (o.blk, o.arg, mkAppN (mkConst ``store_bound) #[A, a, n, b, pa, h, ← sizeProof o.init b])

/-- Whether a type is `F64`, up to reducible unfolding. -/
def isF64 (t : Expr) : MetaM Bool := return (← whnfR t) == (← whnfR (mkConst ``F64))

/-- The binary float operations of Base, by the head of the arithmetic notation. -/
def binOps : List (Name × FOp) :=
  [(``HAdd.hAdd, .fadd), (``HSub.hSub, .fsub), (``HMul.hMul, .fmul), (``HDiv.hDiv, .fdiv)]

/-- Translates a scalar Base term and returns its operand, reusing a term already computed since
the last header. Fails on the first construct that is not Base. -/
partial def lowerExpr (e : Expr) : LowerM Operand := do
  if let some (_, o) := (← read).argOps.find? (·.1 == e) then return o
  if let some (_, r, _) := (← get).known.find? (·.1 == e) then return .reg r
  let notBase {α} : LowerM α := throwError "plato_lower: not a Base term:{indentExpr e}"
  let args := e.getAppArgs
  let .const fn _ := e.getAppFn | notBase
  if e.isConstOf ``Bool.true then return .cI1 true
  if e.isConstOf ``Bool.false then return .cI1 false
  -- `+0.0`, definitionally the float with bits `0`.
  if fn == ``Flt.zero && args.size == 3 && args[2]!.isConstOf ``Bool.false && (← isF64 (← inferType e)) then
    return .cF64 0
  if fn == ``F64.ofUInt64 && args.size == 1 then
    let some n := (← instantiateMVars args[0]!).getAppArgs[1]?.bind (·.rawNatLit?) | notBase
    return .cF64 n.toUInt64
  if fn == ``OfNat.ofNat && args.size == 3 && args[0]!.isConstOf ``UInt64 then
    let some n := args[1]!.rawNatLit? | notBase
    return .cI64 n.toUInt64
  if fn == ``ByteArray.store && args.size == 5 && (← isF64 args[0]!) then
    let b := args[2]!
    let A := args[3]!
    -- A chain of stores: the inner ones first.
    if !(← get).curOuts.contains b && b.isAppOfArity ``ByteArray.store 5 then discard <| lowerExpr b
    let (blk, arg, hb) ← bufAccess b A
    let k := blk - (← read).bufs.size
    let a ← lowerExpr A
    let ox ← lowerExpr args[4]!
    let addr := mkApp2 (mkConst ``Val.ptr) (mkNatLit blk)
      (← mkAppM ``HAdd.hAdd #[← mkNumeral (mkConst ``UInt64) 0, A])
    let gi := Inst.gep (.arg arg) a
    let p ← emit gi .ptr none addr (evalRfl gi addr)
    let si := Inst.storeF64 ox p
    let r ← newReg
    if let some env ← proofEnv? then
      let regs ← regsNow
      let mem := (← get).memNow
      let mem' ← memWith ((← get).curOuts.set! k e)
      let ev (o : Operand) (v : Expr) := rflFor (eqE optValT
        (mkApp3 (mkConst ``Operand.eval) env.args regs (toExpr o)) (someE valT v))
      let bA := mkConst ``ByteArray
      let hm ← rflFor (eqE (optE bA) (← memAtE mem blk) (someE bA b))
      let pf := mkAppN (mkConst ``storeF64_of) #[env.args, mem, toExpr ox, toExpr p, regs,
        mkNatLit blk, b, A, args[4]!, ← ev ox (mkVal .f64 args[4]!), ← ev p addr, hm, hb]
      let pf := hint pf (eqE (optE memT) (mkApp5 (mkConst ``storeF64) mem env.args regs (toExpr ox)
        (toExpr p)) (someE memT mem'))
      modify fun s => { s with vals := s.vals.push mem', pfs := s.pfs.push pf, memNow := mem' }
    modify fun s => { s with insts := s.insts.push (r, si), curOuts := s.curOuts.set! k e }
    return .cI64 0
  let ty ← tyOf (← inferType e)
  if let some (_, op) := binOps.find? (·.1 == fn) then
    unless args.size == 6 do notBase
    let a ← lowerExpr args[4]!
    let b ← lowerExpr args[5]!
    let i ← match ty, op with
      | .f64, _ => pure (Inst.fbin op .f64 a b)
      | .i64, .fadd => pure (.ibin .add a b)
      | .i64, .fmul => pure (.ibin .mul a b)
      | _, _ => notBase
    return ← emit i ty e (mkVal ty e) (evalRfl i (mkVal ty e))
  if fn == ``and && args.size == 2 then
    let i := Inst.and1 (← lowerExpr args[0]!) (← lowerExpr args[1]!)
    return ← emit i .i1 e (mkVal .i1 e) (evalRfl i (mkVal .i1 e))
  if fn == ``Flt.une && args.size == 4 && (← isF64 (← inferType args[2]!)) then
    let i := Inst.fcmpUne .f64 (← lowerExpr args[2]!) (← lowerExpr args[3]!)
    return ← emit i .i1 e (mkVal .i1 e) (evalRfl i (mkVal .i1 e))
  if fn == ``Neg.neg && args.size == 3 && ty == .f64 then
    let i := Inst.fneg .f64 (← lowerExpr args[2]!)
    return ← emit i ty e (mkVal ty e) (evalRfl i (mkVal ty e))
  if fn == ``ByteArray.load && args.size == 4 && (← isF64 args[1]!) then
    let b := args[0]!
    let A := args[3]!
    let (blk, arg, hb) ← bufAccess b A
    let a ← lowerExpr A
    let addr := mkApp2 (mkConst ``Val.ptr) (mkNatLit blk)
      (← mkAppM ``HAdd.hAdd #[← mkNumeral (mkConst ``UInt64) 0, A])
    let gi := Inst.gep (.arg arg) a
    let p ← emit gi .ptr none addr (evalRfl gi addr)
    let li := Inst.loadF64 p
    return ← emit li .f64 e (mkVal .f64 e) fun regs => do
      let some env ← proofEnv? | return default
      let hp ← rflFor (eqE optValT (mkApp3 (mkConst ``Operand.eval) env.args regs (toExpr p))
        (someE valT addr))
      let bA := mkConst ``ByteArray
      let mem := (← get).memNow
      let hm ← rflFor (eqE (optE bA) (← memAtE mem blk) (someE bA b))
      return mkAppN (mkConst ``eval_loadF64) #[env.args, mem, toExpr p, regs, mkNatLit blk,
        b, A, hp, hm, hb]
  notBase

/-- Proof pass: the proof that `insts` run from `regs` and `mem`, with the recorded values and
evaluation proofs, give the registers and memory after them. -/
def runInstsProof (env : ProofEnv) (insts : List (Nat × Inst)) (vals pfs : List Expr)
    (regs mem : Expr) : MetaM Expr := do
  let rmT := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Regs) memT
  let optRM := optE rmT
  let run (l : List (Nat × Inst)) (r : Expr) := mkApp4 (mkConst ``runInsts) env.args (toExpr l) r mem
  match insts, vals, pfs with
  | (d, .storeF64 vo po) :: rest, mem' :: vs, p :: ps =>
    let tail ← runInstsProof env rest vs ps regs mem'
    let final := (← inferType tail).appArg!
    let head := mkAppN (mkConst ``runInsts_store) #[env.args, mem, mem', mkNatLit d, toExpr vo,
      toExpr po, toExpr rest, regs, p]
    let run' (l : List (Nat × Inst)) (m : Expr) := mkApp4 (mkConst ``runInsts) env.args (toExpr l) regs m
    return mkAppN (mkConst ``Eq.trans [1]) #[optRM, run' ((d, .storeF64 vo po) :: rest) mem,
      run' rest mem', final, head, tail]
  | (d, i) :: rest, v :: vs, p :: ps =>
    let regs' := setE regs d v
    let tail ← runInstsProof env rest vs ps regs' mem
    let final := (← inferType tail).appArg!
    let head := mkAppN (mkConst ``runInsts_cons) #[env.args, mem, mkNatLit d, toExpr i,
      toExpr rest, regs, v, p]
    return mkAppN (mkConst ``Eq.trans [1]) #[optRM, run ((d, i) :: rest) regs, run rest regs', final,
      head, tail]
  | _, _, _ => rflFor (eqE optRM (run [] regs)
      (someE rmT (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Regs) memT regs mem)))

/-- Finishes the current block with terminator `t`. Returns the block and the registers after
its instructions. -/
def closeBlock (t : Term) : LowerM (Block × Expr) := do
  let s ← get
  let b : Block := { insts := s.insts.toList, term := t }
  let regs ← regsNow
  set { s with blocks := s.blocks.set! s.cur b }
  return (b, regs)

/-- Proof pass: the proof that the current block `b` steps to `some res`. -/
def stepProof (b : Block) (res : Expr) : LowerM Expr := do
  let some env ← proofEnv? | return default
  let s ← get
  let st := mkState s.cur s.prev s.curRegs s.curMem
  let regs ← regsNow
  let pfn := mkAppN (mkConst ``step_of) #[env.f, env.args, st, toExpr b,
    mkApp (mkConst ``List.nil [0]) entryT, regs, s.memNow]
  let .forallE _ hbTy (.forallE _ hphiTy (.forallE _ hinsTy _ _) _) _ ← inferType pfn
    | throwError "plato_lower: unexpected type of step_of"
  let hins ← runInstsProof env s.insts.toList s.vals.toList s.pfs.toList s.curRegs s.curMem
  let p := mkApp3 pfn (← rflFor hbTy) (← rflFor hphiTy) (hint hins hinsTy)
  return hint p (eqE (optE stepResT) (mkApp3 (mkConst ``step) env.f env.args st) (someE stepResT res))

/-- Proof pass: the region's execution extended by the current block's step `hstep` to `next`. -/
def extendPre (hstep next : Expr) : LowerM Expr := do
  let some env ← proofEnv? | return default
  let s ← get
  let st := mkState s.cur s.prev s.curRegs s.curMem
  let single := mkAppN (mkConst ``Exec.single) #[env.f, env.args, st, next, hstep]
  return mkAppN (mkConst ``Exec.trans) #[env.f, env.args, s.start, st, next, s.pre, single]

/-- The goal of a region with continuation `cont`. -/
def contGoal : Cont → LowerM Expr
  | .ret => return (← read).topGoal
  | .latch k => return (← get).loops[k]!.goal

/-- Ends a region whose value `v` has the scalar components `outs`, each with its operand, type
and term, and the buffer components `vbufs`: returns it, or jumps to the latch of its loop. In the
proof pass, returns the proof of the region's goal. -/
def finishRegion (outs : Array (Operand × Ty × Expr)) (vbufs : Array Expr) (v : Expr) :
    Cont → LowerM Expr
  | .ret => do
    let v? ← match outs with
      | #[] => pure (mkApp (mkConst ``Option.none [0]) valT)
      | #[(_, t, x)] => pure (someE valT (mkVal t x))
      | _ => throwError "plato_lower: a result with more than one scalar:{indentExpr v}"
    let (b, _) ← closeBlock (match outs[0]? with | some (o, t, _) => .ret t o | none => .retVoid)
    let curOuts := (← get).curOuts
    let retE := resultE v? (← memWith curOuts)
    modify fun s => { s with retE := retE, retOuts := vbufs.map curOuts.idxOf }
    let some env ← proofEnv? | return default
    let s ← get
    let res := resultE v? s.memNow
    let hret ← stepProof b (inrE res)
    let p := mkAppN (mkConst ``run_of_exec) #[env.f, env.args, env.mem,
      mkState s.cur s.prev s.curRegs s.curMem, res, s.pre, hret]
    return hint p (← read).topGoal
  | .latch k => do
    let info := (← get).loops[k]!
    -- Each written buffer is in memory: the state's in its place, the others unchanged.
    let cur := (← get).curOuts
    for (b, j) in vbufs.zipIdx do
      unless cur[info.bufKs[j]!]! == b do
        throwError "plato_lower: a loop's new state holds a buffer value other than its buffer's current one:{indentExpr b}"
    for k' in [0:cur.size] do
      unless info.bufKs.contains k' || cur[k']! == info.outerOuts[k']! do
        throwError "plato_lower: a loop writes a buffer that is not in its state:{indentExpr cur[k']!}"
    let iNext ← mkAppM ``HAdd.hAdd #[info.counter, ← mkNumeral (mkConst ``UInt64) 1]
    let oNext ← lowerExpr iNext
    let mut inner := #[]
    for (t, _, _, _) in info.carried do
      let some (_, r, _) := (← get).known.find? (·.1 == t)
        | throwError "plato_lower: a carried value is not in a register:{indentExpr t}"
      inner := inner.push (Operand.reg r)
    let L := (← get).cur
    let (b, regs) ← closeBlock (.br info.H)
    match ← proofEnv? with
    | none =>
      -- The header, now that the latch is known.
      let statePhi : List Phi := (info.stRegs.zip (info.oInits.zip outs)).toList.map
        fun ((r, t), oP, oL, _, _) => ⟨r, t, [(oP, info.P), (oL, L)]⟩
      let phis : List Phi := [⟨info.ri, .i64, [(info.oLo, info.P), (oNext, L)]⟩] ++ statePhi ++
        (info.carried.zip inner).toList.map fun ((_, r, oP, t), oL) => ⟨r, t, [(oP, info.P), (oL, L)]⟩
      let hdr : Block :=
        { phis := phis, insts := [(info.rc, .icmpUlt (.reg info.ri) info.oHi)],
          term := .condBr (.reg info.rc) info.B info.X }
      modify fun s => { s with blocks := s.blocks.set! info.H hdr, latches := s.latches.set! k L }
      return default
    | some env =>
      let size (t : Expr) := mkApp (mkConst ``ByteArray.size) t
      let sizes ← (info.bufKs.zip vbufs).toList.mapM fun (k', b) => do
        let I := (← read).outs[k']!.init
        return (eqE (mkConst ``Nat) (size b) (size I), ← sizeProof I b)
      modify fun s => { s with loops := s.loops.modify k fun l => { l with stepSizes := conjIntro sizes } }
      let hdr := (← read).blocks[info.H]!
      modify fun (s : LState) => { s with blocks := s.blocks.set! info.H hdr }
      let next := mkState info.H L regs (← get).memNow
      let pre ← extendPre (← stepProof b (inlE next)) next
      let phisE := mkApp (mkConst ``Block.phis) (toExpr hdr)
      let vs := mkApp2 info.asg iNext (mkApp2 info.body info.counter info.state)
      let phiT := phisEqE env.args L regs phisE vs
      let execT := execE env.f env.args info.start next
      return mkAppN (mkConst ``Exists.intro [1]) #[mkConst ``Regs, info.goal.appArg!, regs,
        mkApp4 (mkConst ``And.intro) execT phiT pre (← rflFor phiT)]

/-- The kernel of a lowered stage, inside the telescope of its arguments and wrapper `let`s. -/
structure Kernel where
  params : List Ty
  argOps : Array (Expr × Operand)
  /-- The array inputs. -/
  bufs : Array Buf
  /-- The written buffers. -/
  outs : Array Out
  /-- The stage's result from the kernel's value: `ofBuf n` around each written buffer. -/
  readBack : Expr
  /-- The memory, the list of the buffers. -/
  mem : Expr
  /-- The arguments of the call, a list of `Val`. -/
  argList : Expr
  body : Expr
  /-- The type of the kernel's one scalar component, if it has one. -/
  retTy : Option Ty

mutual

/-- Translates a region: `let`s, then a loop or a value. Each `let` value is computed where it is
bound, then substituted, so later uses find it already computed. In the proof pass, returns the
proof of the region's goal. -/
partial def lowerRegion (e : Expr) (cont : Cont) : LowerM Expr := do
  match e with
  | .letE _ ty v b _ =>
    if v.isAppOfArity ``Loop.rangeU64 5 then return ← lowerLoop v cont (some (b.instantiate1 v))
    -- A buffer or a tuple is substituted; its components are translated where they are used.
    if (← hasLLVMTy ty) then discard <| lowerExpr v
    lowerRegion (b.instantiate1 v) cont
  | .mdata _ b => lowerRegion b cont
  | _ =>
    if e.isAppOfArity ``Loop.rangeU64 5 then return ← lowerLoop e cont none
    let (outs, vbufs) ← lowerValue e
    finishRegion outs vbufs e cont

/-- Translates a value that ends a region. Returns its scalar components, each with its operand,
type and term, and its buffer components, each a written buffer's current value after its stores. -/
partial def lowerValue (e : Expr) : LowerM (Array (Operand × Ty × Expr) × Array Expr) := do
  let ty ← whnfR (← inferType e)
  if ty.isConstOf ``ByteArray then
    if !(← get).curOuts.contains e && e.isAppOfArity ``ByteArray.store 5 then discard <| lowerExpr e
    unless (← get).curOuts.contains e do
      throwError "plato_lower: a value other than a written buffer's current value:{indentExpr e}\ncurrent:{(← get).curOuts}"
    return (#[], #[e])
  if ty.isAppOfArity ``Prod 2 then
    let (a, b) ← if e.isAppOfArity ``Prod.mk 4 then pure (e.getArg! 2, e.getArg! 3)
      else pure (← mkProj true e, ← mkProj false e)
    let (sa, ba) ← lowerValue a
    let (sb, bb) ← lowerValue b
    return (sa ++ sb, ba ++ bb)
  return (#[(← lowerExpr e, ← tyOf ty, e)], #[])

/-- Translates a loop: a header carrying the counter, the state's scalar components and the values
the body or the rest reads; the body, ending at the latch; and the exit, which continues with
`after` (the rest of the region, with the loop's result substituted), or ends the region with the
loop's result. A state component that is a written buffer stays in memory: the memory at the
header holds it, and the invariant is that it keeps its size. -/
partial def lowerLoop (e : Expr) (cont : Cont) (after : Option Expr) : LowerM Expr := do
  let #[S, lo, hi, init, body] := e.getAppArgs | unreachable!
  let .lam ni _ (.lam ns _ _ _) _ := body
    | throwError "plato_lower: a loop body is not a function of the counter and the state"
  let initLeaves ← stateLeaves init
  let oLo ← lowerExpr lo
  let oHi ← lowerExpr hi
  let mut oInits := #[]
  -- Each buffer component is the written buffer whose current value it starts from.
  let outerOuts := (← get).curOuts
  let mut bufKs := #[]
  for (l, t?) in initLeaves do
    match t? with
    | some _ => oInits := oInits.push (← lowerExpr (projReduce l))
    | none =>
      let some k := (List.range outerOuts.size).find? fun k =>
          outerOuts[k]! == projReduce l && !bufKs.contains k
        | throwError "plato_lower: a loop starts from a buffer value that is no written buffer's current one:{indentExpr (projReduce l)}\ncurrent:{outerOuts}"
      bufKs := bufKs.push k
  let needs : Array Expr ← match cont with
    | .ret => pure #[]
    | .latch k => do
      let info := (← get).loops[k]!
      pure (#[info.counter] ++ info.carried.map (·.1))
  let H ← newBlock
  let B ← newBlock
  let X ← newBlock
  let ri ← newReg
  let mut stRegs := #[]
  for (_, t?) in initLeaves do
    if let some t := t? then stRegs := stRegs.push (← newReg, t)
  let mut carried := #[]
  for (t, r, ty) in (← get).known do
    if (body.find? (· == t)).isSome || needs.contains t || t == hi ||
        (after.any fun a => (a.find? (· == t)).isSome) then
      carried := carried.push (t, ← newReg, Operand.reg r, ty)
  let rc ← newReg
  let oHi := match carried.find? (·.1 == hi) with
    | some (_, r, _, _) => .reg r
    | none => oHi
  let P := (← get).cur
  let (bP, regsP) ← closeBlock (.br H)
  let env? ← proofEnv?
  let memP := (← get).memNow
  let st1 := mkState H P regsP memP
  let preP ← if env?.isSome then extendPre (← stepProof bP (inlE st1)) st1 else pure default
  let outerStart := (← get).start
  let k := (← get).loops.size
  let L := (← read).latches[k]?.getD 0
  -- The written buffers with a state's buffer components in their places, the memory at the
  -- header, and the invariant: each component has its buffer's initial size.
  let size (t : Expr) := mkApp (mkConst ``ByteArray.size) t
  let outsWith (st : Expr) : MetaM (Array Expr) := do
    let bs ← bufLeaves st
    return (bufKs.zip bs).foldl (fun acc (k, b) => acc.set! k b) outerOuts
  let outs := (← read).outs
  let sizeProps (st : Expr) : LowerM (List Expr) := do
    return ((bufKs.zip (← bufLeaves st)).map fun (k, b) =>
      eqE (mkConst ``Nat) (size b) (size outs[k]!.init)).toList
  let (mm, inv) ← withLocalDecl `s .default S fun s' => do
    if bufKs.isEmpty then
      return (← mkLambdaFVars #[s'] memP, ← mkLambdaFVars #[s'] (mkConst ``True))
    return (← mkLambdaFVars #[s'] (← memWith (← outsWith s')),
      ← mkLambdaFVars #[s'] (mkConj (← sizeProps s')))
  -- Proof pass: records the size of each buffer component of `st` from a proof `h` of `inv st`.
  let pushSizes (st h : Expr) : LowerM Unit := do
    let props ← sizeProps st
    let bs ← bufLeaves st
    modify fun (x : LState) => { x with sizeHyps := x.sizeHyps ++ (bs.zip (conjProjs h props).toArray) }
  -- The natural-number values of the bounds, for the bounds inside the body.
  let natBounds ← if env?.isSome then pure (some (← natOfU64 lo, ← natOfU64 hi)) else pure none
  withLocalDecl ni .default (mkConst ``UInt64) fun i => withLocalDecl ns .default S fun s => do
    let sLeaves := (← stateLeaves s).filterMap fun (l, t?) => t?.map (l, ·)
    let stateKnown := (sLeaves.zip stRegs).map fun ((l, t), (r, _)) => (l, r, t)
    let asg ← if env?.isNone then pure default else do
      let entries := #[(ri, mkVal .i64 i)] ++ stateKnown.map (fun (l, r, t) => (r, mkVal t l)) ++
        carried.map fun (t, r, _, ty) => (r, mkVal ty t)
      let l ← mkListLit entryT (entries.toList.map fun (r, v) =>
        mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) valT (mkNatLit r) v)
      mkLambdaFVars #[i, s] l
    let info : LoopInfo :=
      { H := H, B := B, X := X, P := P, bufKs, outerOuts, ri := ri, rc := rc, stRegs := stRegs,
        carried := carried, oLo := oLo, oInits := oInits, oHi := oHi, counter := i, state := s,
        asg := asg, body := body }
    modify fun (st : LState) => { st with loops := st.loops.push info, latches := st.latches.push 0 }
    let bodyKnown := #[(i, ri, Ty.i64)] ++ stateKnown ++ carried.map fun (t, r, _, ty) => (t, r, ty)
    let sOuts ← outsWith s
    modify fun (st : LState) => { st with cur := B, prev := H, insts := #[], known := bodyKnown, vals := #[],
                                          pfs := #[], curOuts := sOuts }
    -- The body, and in the proof pass its proof for one iteration.
    let hbody? ← match env?, natBounds with
      | some env, some ((_, plo), (_, phi)) =>
        withLocalDecl `R .default (mkConst ``Regs) fun R => do
        withLocalDecl `hlo .default (← mkAppM ``LE.le #[lo, i]) fun hlo => do
        withLocalDecl `hlt .default (← mkAppM ``LT.lt #[i, hi]) fun hlt => do
        withLocalDecl `hinv .default (inv.beta #[s]) fun hinv => do
          let regsB := setE (mkApp2 (mkConst ``setAll) R (mkApp2 asg i s)) rc
            (mkVal .i1 (mkConst ``Bool.true))
          let memB := mm.beta #[s]
          let start := mkState B H regsB memB
          let phisE := mkApp (mkConst ``Block.phis) (toExpr (← read).blocks[H]!)
          let iNext ← mkAppM ``HAdd.hAdd #[i, ← mkNumeral (mkConst ``UInt64) 1]
          let goal ← withLocalDecl `R' .default (mkConst ``Regs) fun R' => do
            let ex := execE env.f env.args start (mkState H L R' (mm.beta #[mkApp2 body i s]))
            let ph := phisEqE env.args L R' phisE (mkApp2 asg iNext (mkApp2 body i s))
            return mkApp2 (mkConst ``Exists [1]) (mkConst ``Regs)
              (← mkLambdaFVars #[R'] (mkApp2 (mkConst ``And) ex ph))
          let pre := mkAppN (mkConst ``Exec.refl) #[env.f, env.args, start]
          modify fun (st : LState) => { st with loops := st.loops.modify k fun l => { l with start := start, goal := goal } }
          enterMem regsB memB
          let hyps := (← get).sizeHyps
          modify fun (st : LState) => { st with start := start, pre := pre }
          pushSizes s hinv
          -- The counter's bounds as natural numbers, for `discharge_bounds`.
          let f1 ← mkAppM ``le_toNat_of #[hlo, plo]
          let f2 ← mkAppM ``lt_toNat_of #[hlt, phi]
          let t2 ← inferType f2
          let pf ← withLocalDecl `hlo' .default (← inferType f1) fun h1 =>
            withLocalDecl `hlt' .default t2 fun h2 => do
              mkLambdaFVars #[h1, h2] (← lowerRegion (body.beta #[i, s]) (.latch k))
          modify fun (st : LState) => { st with sizeHyps := hyps }
          let hstep ← mkLambdaFVars #[i, s, hinv]
            (hint (← get).loops[k]!.stepSizes (inv.beta #[mkApp2 body i s]))
          pure (some (← mkLambdaFVars #[i, s, R, hlo, hlt, hinv] (mkApp2 pf f1 f2), hstep))
      | _, _ =>
        discard <| lowerRegion (body.beta #[i, s]) (.latch k)
        pure none
    -- The exit: the loop's result, then the rest of the region.
    let eLeaves := (← stateLeaves e).filterMap fun (l, t?) => t?.map (l, ·)
    let exitKnown := carried.map (fun (tm, r, _, ty) => (tm, r, ty)) ++
      (eLeaves.zip stRegs).map fun ((l, t), (r, _)) => (l, r, t)
    let eOuts ← outsWith e
    modify fun (st : LState) => { st with cur := X, prev := H, insts := #[], known := exitKnown, vals := #[],
                                          pfs := #[], start := outerStart, curOuts := eOuts }
    let exit : LowerM Expr := match after with
      | some rest => lowerRegion rest cont
      | none => do
        let (outs, vbufs) ← lowerValue e
        finishRegion outs vbufs e cont
    let (some env, some (hbody, hstep)) := (env?, hbody?) | exit
    let c := mkAppN (mkConst ``exec_loop) #[env.f, env.args, S, mkNatLit H, mkNatLit B,
      mkNatLit X, mkNatLit P, mkNatLit L, mkNatLit ri, mkNatLit rc, toExpr (← read).blocks[H]!,
      toExpr oHi, lo, hi, init, body, asg, mm, inv]
    let .forallE _ hHTy (.forallE _ hinsTy (.forallE _ htermTy (.forallE _ hriTy
        (.forallE _ hhiTy _ _) _) _) _) _ ← inferType c
      | throwError "plato_lower: unexpected type of exec_loop"
    let forallRfl (t : Expr) : MetaM Expr := forallTelescope t fun xs eq => do
      mkLambdaFVars xs (← rflFor eq)
    let c := mkAppN c #[← rflFor hHTy, ← rflFor hinsTy, ← rflFor htermTy, ← forallRfl hriTy,
      ← forallRfl hhiTy, regsP]
    let .forallE _ hentryTy (.forallE _ _ (.forallE _ hpresTy (.forallE _ hbodyTy _ _) _) _) _ ← inferType c
      | throwError "plato_lower: unexpected type of exec_loop"
    -- The invariant initially, by `sizeProof`; a step keeps it by the proof made at the latch.
    let sizesOf (st : Expr) : LowerM Expr := do
      let props ← sizeProps st
      let pfs ← (bufKs.zip (← bufLeaves st)).toList.mapM fun (k, b) => sizeProof outs[k]!.init b
      return conjIntro (props.zip pfs)
    let hinit ← sizesOf init
    let hpres ← forallTelescope hpresTy fun xs _ => mkLambdaFVars xs (mkApp3 hstep xs[0]! xs[1]! xs[4]!)
    let hloop := mkAppN c #[← rflFor hentryTy, hinit, hpres, hint hbody hbodyTy]
    -- The loop's result keeps the invariant: its buffer components' sizes for the rest.
    pushSizes e (mkAppN (mkConst ``Loop.rangeU64_inv [0]) #[S, inv, lo, hi, init, body, hinit, hstep])
    let p1 := (← inferType hloop).appArg!
    let goal ← contGoal cont
    withLocalDecl `R' .default (mkConst ``Regs) fun R' => do
      let ex2 := p1.beta #[R']
      let p2 := ex2.appArg!
      withLocalDecl `h .default ex2 fun h1 => withLocalDecl `iEnd .default (mkConst ``UInt64) fun iEnd => do
        let hexTy := p2.beta #[iEnd]
        withLocalDecl `hex .default hexTy fun hex => do
          let stX := hexTy.appArg!
          let some regsX := stX.getAppArgs[2]? | throwError "plato_lower: unexpected exit state"
          let some memX := stX.getAppArgs[3]? | throwError "plato_lower: unexpected exit state"
          enterMem regsX memX.headBeta
          let preX := mkAppN (mkConst ``Exec.trans) #[env.f, env.args, outerStart, st1, stX, preP, hex]
          modify fun (st : LState) => { st with pre := preX }
          let rest ← exit
          let inner := mkAppN (mkConst ``Exists.elim [1]) #[mkConst ``UInt64, p2, goal, h1,
            ← mkLambdaFVars #[iEnd, hex] rest]
          return mkAppN (mkConst ``Exists.elim [1]) #[mkConst ``Regs, p1, goal, hloop,
            ← mkLambdaFVars #[R', h1] inner]
end

/-- The LLVM type of a scalar argument's type, if it is one. -/
def scalarTy? (t : Expr) : MetaM (Option Ty) := do
  if ← isDefEq t (mkConst ``F64) then return some .f64
  if ← isDefEq t (mkConst ``UInt64) then return some .i64
  return none

/-- The written buffers' initial values in a kernel `e`: the buffer components of its first loop's
initial state, looking into a component that is itself a loop's result. -/
partial def writtenInits (e : Expr) : MetaM (Array Expr) := do
  let isLoop (t : Expr) := t.isAppOfArity ``Loop.rangeU64 5
  let fromLoop (L : Expr) : MetaM (Array Expr) := do
    let mut r := #[]
    for l in ← bufLeaves (L.getArg! 3) do
      let l := projReduce l
      if (l.find? isLoop).isSome then r := r ++ (← writtenInits l) else r := r.push l
    return r
  match e with
  | .letE _ _ v b _ => if isLoop v then fromLoop v else writtenInits (b.instantiate1 v)
  | .mdata _ b => writtenInits b
  | _ =>
    let mut base := e
    while base.isAppOfArity ``Prod.fst 3 || base.isAppOfArity ``Prod.snd 3 do base := base.appArg!
    if isLoop base then fromLoop base else return #[]

/-- Splits a stage's final value into the kernel's value and the stage's result read from it:
`PackedArray.ofBuf n x` gives `x`, componentwise through pairs. -/
partial def splitRead (V : Expr) : MetaM (Expr × (Expr → MetaM Expr)) := do
  if V.isAppOfArity ``PackedArray.ofBuf 4 then
    return (V.appArg!, fun v => pure (mkApp V.appFn! v))
  if V.isAppOfArity ``Prod.mk 4 then
    let (a, ra) ← splitRead (V.getArg! 2)
    let (b, rb) ← splitRead (V.getArg! 3)
    if a == V.getArg! 2 && b == V.getArg! 3 then return (V, pure)
    return (← mkAppM ``Prod.mk #[a, b], fun v => do
      mkAppM ``Prod.mk #[← ra (← mkProj true v), ← rb (← mkProj false v)])
  return (V, pure)

/-- Opens the `let`s at the start of `e` as local definitions and calls `k` on the rest; closes
them again around its result. -/
partial def withLets (e : Expr) (k : Array Expr → Expr → MetaM (Expr × α)) (lets : Array Expr := #[]) :
    MetaM (Expr × α) := do
  match e with
  | .letE n ty v b _ => withLetDecl n ty v fun x => withLets (b.instantiate1 x) k (lets.push x)
  | .mdata _ b => withLets b k lets
  | _ =>
    let (e', a) ← k lets e
    return (← mkLetFVars lets e' (usedLetOnly := false), a)

/-- The kernel, given the arguments `xs`, the wrapper `let`s `ws` and the rest of the body. The
final value's `PackedArray.ofBuf n x` become their buffers `x`, which the stage reads back. The
initial values of the written buffers become the last memory blocks; an input that is such an
initial value has no block of its own. -/
def mkKernel (xs ws : Array Expr) (body : Expr) : MetaM Kernel := do
  let (body, readBack) ← withLets body fun lets V => do
    let (V', rb) ← splitRead V
    let readBack ← withLocalDecl `v .default (← inferType V') fun v => do mkLambdaFVars #[v] (← rb v)
    if lets.any fun x => readBack.containsFVar x.fvarId! then
      throwError "plato_lower: the result is not read from the kernel's value alone:{indentExpr V}"
    return (V', readBack)
  let inits ← writtenInits body
  let mut params := #[]
  let mut argOps := #[]
  let mut vals := #[]
  for x in xs ++ ws do
    if let some t ← scalarTy? (← inferType x) then
      argOps := argOps.push (x, Operand.arg params.size)
      vals := vals.push (mkVal t x)
      params := params.push t
  let mut bufs := #[]
  for x in xs do
    let ty ← whnfR (← inferType x)
    unless ty.isAppOfArity ``PackedArray 3 do continue
    let .app (.app (.const ``Subtype [u]) α) pred ← whnfD ty | continue
    let buf := mkApp3 (mkConst ``Subtype.val [u]) α pred x
    if inits.contains buf then continue
    let blk := bufs.size
    bufs := bufs.push { x, buf, blk, arg := params.size }
    vals := vals.push (mkApp2 (mkConst ``Val.ptr) (mkNatLit blk) (← mkNumeral (mkConst ``UInt64) 0))
    params := params.push .ptr
  let mut outs := #[]
  for I in inits do
    let blk := bufs.size + outs.size
    outs := outs.push { init := I, blk, arg := params.size : Out }
    vals := vals.push (mkApp2 (mkConst ``Val.ptr) (mkNatLit blk) (← mkNumeral (mkConst ``UInt64) 0))
    params := params.push .ptr
  let mem ← mkListLit (mkConst ``ByteArray) ((bufs.map (·.buf)) ++ inits).toList
  let argList ← mkListLit valT vals.toList
  let scalars := (← stateLeaves body).filterMap (·.2)
  let retTy ← match scalars with
    | #[] => pure none
    | #[t] => pure (some t)
    | _ => throwError "plato_lower: a kernel value with more than one scalar:{indentExpr body}"
  return { params := params.toList, argOps := argOps, bufs, outs, readBack, mem, argList := argList,
           body := body, retTy }

/-- Opens the wrapper `let`s at the start of `body` as local definitions: those whose values use
only the non-scalar arguments and earlier wrappers. -/
partial def peelWrappers {α} (xs ws nonScalar : Array Expr) (body : Expr)
    (k : Array Expr → Array Expr → Kernel → Term.TermElabM α) : Term.TermElabM α := do
  if let .letE n ty v b _ := body then
    if v.hasFVar && !v.hasAnyFVar (fun x => !nonScalar.contains (.fvar x)) then
      return ← withLetDecl n ty v fun w =>
        peelWrappers xs (ws.push w) (nonScalar.push w) (b.instantiate1 w) k
  k xs ws (← mkKernel xs ws body)

/-- Opens the telescope of a stage `fun xs => let wrappers; body`: the arguments, then, as local
definitions, the leading `let`s whose values use only non-scalar arguments (such as `UInt64`
sizes). Calls `k` with the arguments, the wrappers and the kernel. The body is first put in a
definitionally equal form: `let`s floated out of values (`float_lets`), so the wrappers come
first, and projections written with their arguments' types (`canonProj`), so equal projections
are equal terms. -/
def withKernel {α} (val : Expr) (k : Array Expr → Array Expr → Kernel → Term.TermElabM α) :
    Term.TermElabM α :=
  lambdaTelescope val fun xs body => do
    let body ← canonProj (floatLetsIn body)
    let nonScalar ← xs.filterM fun x => return (← scalarTy? (← inferType x)).isNone
    peelWrappers xs #[] nonScalar body k

/-- Runs one pass of the translator over a kernel; returns the proof of `ctx.topGoal` (in the
proof pass) and the final state. -/
def lowerPass (kn : Kernel) (ctx : Ctx) : Term.TermElabM (Expr × LState) := do
  let regs0 := Expr.lam `r (mkConst ``Nat) (mkApp (mkConst ``Option.none [0]) valT) .default
  let start := mkState 0 0 regs0 kn.mem
  let pre := match ctx.env with
    | some env => mkAppN (mkConst ``Exec.refl) #[env.f, env.args, start]
    | none => default
  let init : LState := { blocks := #[{ insts := [], term := .br 0 }], curRegs := regs0, curMem := kn.mem,
                         memNow := kn.mem, curOuts := kn.outs.map (·.init),
                         start := start, pre := pre }
  (lowerRegion kn.body .ret ctx).run init

/-- `funext` over the arguments `xs`: `f = g` from a proof `p` of `f xs = g xs`. -/
def funextAll (f g : Expr) (xs : Array Expr) (p : Expr) : MetaM Expr := do
  let mut p := p
  for j in (List.range xs.size).reverse do
    let x := xs[j]!
    let fj := mkAppN f (xs.extract 0 j)
    let gj := mkAppN g (xs.extract 0 j)
    let α ← inferType x
    let bx ← inferType (mkApp fj x)
    p := mkAppN (mkConst ``funext [← getLevel α, ← getLevel bx])
      #[α, ← mkLambdaFVars #[x] bx, fj, gj, ← mkLambdaFVars #[x] p]
  return p

/-- A value of type `ty` read from a call's result `r`: its scalar is the returned value, and its
buffer components, from the `j`-th on, are the memory blocks `blks`. Returns the next `j`. -/
partial def readValue (blks : Array Nat) (r ty : Expr) (j : Nat) : MetaM (Expr × Nat) := do
  let ty' ← whnfR ty
  if ty'.isConstOf ``ByteArray then
    return (mkApp2 (mkConst ``resultBuf) (mkNatLit blks[j]!) r, j + 1)
  if ty'.isAppOfArity ``Prod 2 then
    let (a, j) ← readValue blks r (ty'.getArg! 0) j
    let (b, j) ← readValue blks r (ty'.getArg! 1) j
    return (← mkAppM ``Prod.mk #[a, b], j)
  match ← tyOf ty with
  | .f64 => return (mkApp (mkConst ``resultF64) r, j)
  | .i1 => return (mkApp (mkConst ``resultI1) r, j)
  | t => throwError "plato_lower: no result of type {repr t}"

/-- `plato_lower NAME := PREV as "symbol"` translates the Base kernel of `PREV` to the LLVM
function `NAME.llvm` named `symbol`. `NAME` keeps `PREV`'s wrapper `let`s, calls `NAME.llvm`
through the semantics on the buffers and arguments, `let r := run …`, and reads its result from
`r`; `NAME.eq : PREV = NAME` is checked by the kernel. -/
syntax (name := platoLower) (docComment)? "plato_lower " ident " := " ident " as " str : command

@[command_elab platoLower]
def elabPlatoLower : CommandElab := fun stx => do
  let name := stx[2].getId
  let prev := stx[4].getId
  let some sym := stx[6].isStrLit? | throwError "plato_lower: expected a symbol name"
  liftTermElabM do
    let info ← getConstInfoDefn prev
    let llvm := name ++ `llvm
    let (val, pf) ← withKernel info.value fun xs ws kn => do
      -- A wrapper `n := N.toUInt64` has the natural-number value `N`.
      let mut natVals := #[]
      for w in ws do
        let some v ← w.fvarId!.getValue? | continue
        if v.isAppOfArity ``Nat.toUInt64 1 then
          let h ← proveBound (← mkAppM ``LT.lt #[v.appArg!, ← twoPow64])
          natVals := natVals.push (w, v.appArg!, hint (← mkAppM ``eq_toNat_toUInt64 #[h])
            (← mkEq v.appArg! (mkApp (mkConst ``UInt64.toNat) w)))
      let ctx : Ctx := { argOps := kn.argOps, bufs := kn.bufs, outs := kn.outs, natVals := natVals }
      let (_, s1) ← lowerPass kn ctx
      let func : Func := { name := sym, params := kn.params, retTy := kn.retTy, blocks := s1.blocks.toList }
      -- Compiled, so `plato_native` can evaluate it.
      addAndCompile <| .defnDecl {
        name := llvm, levelParams := [], type := mkConst ``Func, value := toExpr func
        hints := .abbrev, safety := .safe }
      let f := mkConst llvm
      let runE := mkApp3 (mkConst ``run) f kn.mem kn.argList
      let ret := someE resultT s1.retE
      let env : ProofEnv := { f := f, mem := kn.mem, args := kn.argList }
      let ctx2 := { ctx with env := some env, topGoal := eqE (optE resultT) runE ret,
                             blocks := s1.blocks, latches := s1.latches }
      let (thm, s2) ← lowerPass kn ctx2
      unless toExpr s2.blocks.toList == toExpr func.blocks do
        throwError "plato_lower: the proof pass emitted a different function"
      -- The stage's result read from the call: the kernel's value rebuilt from the returned
      -- scalar and the written buffers' blocks, then read back.
      let read ← withLocalDecl `r .default (optE resultT) fun r => do
        let blks := s1.retOuts.map fun k => kn.outs[k]!.blk
        let (v, _) ← readValue blks r (← inferType kn.body) 0
        mkLambdaFVars #[r] (reduceProjs (kn.readBack.beta #[v]))
      let resTy ← inferType (kn.readBack.beta #[kn.body])
      -- `PREV xs = NAME xs`, from `read (some (…)) = PREV xs` by definition.
      let cg := mkAppN (mkConst ``congrArg [1, ← getLevel resTy]) #[optE resultT, resTy, runE, ret,
        read, thm]
      let leaf := mkAppN (mkConst ``Eq.symm [← getLevel resTy]) #[resTy, read.beta #[runE],
        read.beta #[ret], cg]
      let body ← withLetDecl `r (optE resultT) runE fun r => do
        mkLetFVars #[r] (read.beta #[r]) (usedLetOnly := false)
      let leaf := hint (← mkLambdaFVars ws leaf)
        (← mkEq (mkAppN (mkConst prev) xs) (mkAppN (mkConst name) xs))
      return (← mkLambdaFVars (xs ++ ws) body, ← funextAll (mkConst prev) (mkConst name) xs leaf)
    addStageDef name info.type val
    addStageDoc name stx[0]
    let eqTy ← mkEq (mkConst prev) (mkConst name)
    addStageThm (name ++ `eq) eqTy (hint pf eqTy)
    addStageChain name prev (← mkAppM ``Cert.exact #[mkConst (name ++ `eq)])

/-- The value of LLVM type `t` with bits `b`. -/
def valOfBits (t : Ty) (b : UInt64) : Val :=
  match t with
  | .f64 => .f64 (F64.ofUInt64 b)
  | .i1 => .i1 (b != 0)
  | _ => .i64 b

/-- A call's result from the runtime's: the returned value of type `retTy`, if any, from its
bits, and the memory, the read buffers then the written ones. -/
def nativeResult (retTy : Option Ty) (reads : Array ByteArray) (p : UInt64 × Array ByteArray) :
    Option Result :=
  some (retTy.map (valOfBits · p.1), reads.toList ++ p.2.toList)

/-- The pointer parameters of `f` that it stores through: those whose `getelementptr` gives the
pointer of a `store`. -/
def Func.writtenParams (f : Func) : List Nat := Id.run do
  let insts := f.blocks.flatMap (·.insts)
  let mut out := []
  for (_, i) in insts do
    if let .storeF64 _ (.reg r) := i then
      if let some (_, .gep (.arg a) _) := insts.find? (·.1 == r) then
        unless out.contains a do out := out ++ [a]
  return out

/-- The runtime call replacing `run f [b₀, …] [v₀, …]`: the entry point called on the bits of each
scalar argument, the first `nReads` buffers, which it only reads, and the others, which it writes
and returns. -/
def nativeCall (entry : Expr) (retTy : Option Ty) (nReads : Nat) (t : Expr) : Option Expr := do
  guard (t.isAppOfArity ``run 3)
  let #[_, mem, args] := t.getAppArgs | none
  let (_, memL) ← mem.listLit?
  let bA := mkConst ``ByteArray
  let arrOf (l : List Expr) := mkApp2 (mkConst ``List.toArray [0]) bA
    (l.foldr (fun b acc => mkApp3 (mkConst ``List.cons [0]) bA b acc) (mkApp (mkConst ``List.nil [0]) bA))
  let (_, vals) ← args.listLit?
  let bits := vals.filterMap fun v =>
    if v.isAppOfArity ``Val.f64 1 then some (mkApp (mkConst ``F64.toUInt64) v.appArg!)
    else if v.isAppOfArity ``Val.i64 1 then some v.appArg!
    else none
  let arr := bits.foldl (init := mkApp (mkConst ``FloatArray.emptyWithCapacity) (mkNatLit vals.length))
    fun a b => mkApp2 (mkConst ``FloatArray.push) a (mkApp (mkConst ``Float.ofBits) b)
  let reads := arrOf (memL.take nReads)
  let call := mkApp4 (mkConst ``Plato.Runtime.call) entry arr reads (arrOf (memL.drop nReads))
  return mkApp3 (mkConst ``nativeResult) (toExpr retTy) reads call

/-- `plato_native NAME := STAGE` makes the stage `STAGE` from `plato_lower` callable: `NAME` equals
`STAGE` (`NAME.eq`, by `rfl`) and carries its certificate, and runs as `NAME.run`, which keeps the
stage's wrapper `let`s and calls the JIT-compiled LLVM program through the runtime.
`NAME.llvmText` is the compiled module. Trusted: see "The native boundary" in `docs/SPEC.md`. -/
syntax (name := platoNative) (docComment)? "plato_native " ident " := " ident : command

@[command_elab platoNative]
def elabPlatoNative : CommandElab := fun stx => do
  let name := stx[2].getId
  let stage := stx[4].getId
  let f ← liftTermElabM do unsafe evalExpr Func (mkConst ``Func) (mkConst (stage ++ `llvm))
  let text := f.printModule
  -- The runtime copies a written buffer that Lean shares, so the buffers the code writes must be
  -- the last ones, which it passes as written.
  let ptrs := (f.params.zipIdx.filter (·.1 == .ptr)).map (·.2)
  let written := f.writtenParams
  let nReads := ptrs.length - written.length
  unless written.all (ptrs.drop nReads).contains do
    throwError "plato_native: the function writes a buffer other than its last ones"
  elabCommand (← `(/-- The LLVM module the JIT runtime compiles. -/
    def $(mkIdent (name ++ `llvmText)) : String := $(quote text)))
  elabCommand (← `(/-- The runtime's cache key of the module. -/
    def $(mkIdent (name ++ `key)) : UInt64 := UInt64.ofNat $(quote (Plato.Runtime.key text).toNat)))
  liftTermElabM do
    let info ← getConstInfoDefn stage
    let entry := mkApp3 (mkConst ``Plato.Runtime.entryPure) (mkConst (name ++ `key))
      (mkConst (name ++ `llvmText)) (mkStrLit f.entryName)
    addAndCompile <| .defnDecl {
      name := name ++ `run, levelParams := [], type := info.type
      value := info.value.replace (nativeCall entry f.retTy nReads), hints := .opaque, safety := .safe }
    addDocStringCore (name ++ `run) "Calls the JIT-compiled code, passing each argument as its bits."
  elabCommand (← `(@[implemented_by $(mkIdent (name ++ `run))]
    noncomputable def $(mkIdent name) : type_of% $(mkIdent stage) := $(mkIdent stage)))
  liftTermElabM do
    addStageDoc name stx[0]
    let eqTy ← mkEq (mkConst stage) (mkConst name)
    addStageThm (name ++ `eq) eqTy (← mkExpectedTypeHint (← mkEqRefl (mkConst stage)) eqTy)
    addStageChain name stage (← mkAppM ``Cert.exact #[mkConst (name ++ `eq)])

end Plato.LLVM
