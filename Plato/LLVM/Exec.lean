import Plato.LLVM.Semantics
import Plato.Loop

/-!
Reasoning about executions of the LLVM semantics. `Exec s t` says execution goes from state `s`
to state `t` by whole blocks, with the memory part of the state. `run_of_exec` turns an
execution that ends in a `ret` into the function's meaning, and `exec_loop` proves a loop correct once, by induction: the translator's
proofs instantiate it with the loop's header and a proof for one iteration of its body.
-/

namespace Plato.LLVM

noncomputable section

variable {f : Func} {args : List Val}

/-- Execution goes from state `s` to state `t` by zero or more blocks. -/
def Exec (f : Func) (args : List Val) : State → State → Prop :=
  Relation.ReflTransGen fun s t => step f args s = some (.inl t)

/-- A register operand is the register's value. -/
@[simp] theorem Operand.eval_reg {regs : Regs} (n : Nat) : (Operand.reg n).eval args regs = regs n := rfl

/-- No blocks. -/
theorem Exec.refl (s : State) : Exec f args s s := Relation.ReflTransGen.refl

/-- One block. -/
theorem Exec.single {s t : State} (h : step f args s = some (.inl t)) : Exec f args s t :=
  Relation.ReflTransGen.single h

/-- One block, then more. -/
theorem Exec.head {s t u : State} (h : step f args s = some (.inl t))
    (h' : Exec f args t u) : Exec f args s u :=
  Relation.ReflTransGen.head h h'

/-- Executions compose. -/
theorem Exec.trans {s t u : State} (h : Exec f args s t) (h' : Exec f args t u) :
    Exec f args s u :=
  Relation.ReflTransGen.trans h h'

/-- A budget that returns a result still returns it with more budget. -/
theorem runFor_mono {n : Nat} {s : State} {r : Result} (h : runFor f args n s = some r) (k : Nat) :
    runFor f args (n + k) s = some r := by
  induction n generalizing s with
  | zero => simp [runFor] at h
  | succ n ih =>
    rw [Nat.add_right_comm]
    unfold runFor at h ⊢
    split at h
    · simp_all
    · rename_i s' _; simp_all [ih h]
    · simp at h

/-- Two budgets that both return give the same result. -/
theorem call_det {mem : Mem} {n m : Nat} {r r' : Result} (h : call f mem args n = some r)
    (h' : call f mem args m = some r') : r = r' := by
  have := runFor_mono h m
  have := runFor_mono h' n
  rw [Nat.add_comm] at this
  simp_all [call]

/-- `run` is the result of any budget that returns. -/
theorem run_eq_of_call {mem : Mem} {n : Nat} {r : Result} (h : call f mem args n = some r) :
    run f mem args = some r := by
  have hex : ∃ r n, call f mem args n = some r := ⟨r, n, h⟩
  rw [run, dite_eq_left hex]
  obtain ⟨n', h'⟩ := Classical.choose_spec hex
  rw [call_det h' h]

/-- An execution that reaches a block returning `r` returns `r` for some budget. -/
theorem runFor_of_exec {s t : State} {r : Result} (h : Exec f args s t)
    (hret : step f args t = some (.inr r)) : ∃ n, runFor f args n s = some r := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, by simp [runFor, hret]⟩
  | head hst _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp [runFor, hst, hn]⟩

/-- The meaning of a function, from an execution from the start to a block returning `r`. -/
theorem run_of_exec {mem : Mem} {t : State} {r : Result} (h : Exec f args (initState mem) t)
    (hret : step f args t = some (.inr r)) : run f mem args = some r := by
  obtain ⟨n, hn⟩ := runFor_of_exec h hret
  exact run_eq_of_call hn

/-- A block's step from its parts: the `phi` values, the registers and memory after its
instructions, and what its terminator does with them. -/
theorem step_of {s : State} {b : Block} {vs : List (Nat × Val)} {regs : Regs} {mem : Mem}
    (hb : f.blocks[s.cur]? = some b) (hphi : evalPhis args s.prev s.regs b.phis = some vs)
    (hins : runInsts args b.insts (setAll s.regs vs) s.mem = some (regs, mem)) :
    step f args s = b.term.next args s.cur regs mem := by
  simp only [step, hb, hphi, hins]

/-- Running a value instruction, then the rest. -/
theorem runInsts_cons {mem : Mem} {d : Nat} {i : Inst} {rest : List (Nat × Inst)} {regs : Regs}
    {v : Val} (h : i.eval mem args regs = some v) :
    runInsts args ((d, i) :: rest) regs mem = runInsts args rest (regs.set d v) mem := by
  cases i <;> simp_all [runInsts, Inst.eval]

/-- Running a store, then the rest. -/
theorem runInsts_store {mem mem' : Mem} {d : Nat} {v p : Operand} {rest : List (Nat × Inst)}
    {regs : Regs} (h : storeF64 mem args regs v p = some mem') :
    runInsts args ((d, .storeF64 v p) :: rest) regs mem = runInsts args rest regs mem' := by
  simp only [runInsts, h]

/-- A load at byte `a` of block `blk`, holding the buffer `b`, with the eight bytes inside. -/
theorem eval_loadF64 {mem : Mem} {p : Operand} {regs : Regs} {blk : Nat} {b : ByteArray}
    {a : UInt64} (hp : p.eval args regs = some (.ptr blk (0 + a))) (hm : mem[blk]? = some b)
    (hb : a.toNat + 8 ≤ b.size) :
    (Inst.loadF64 p).eval mem args regs = some (.f64 (b.load F64 a)) := by
  simp only [Inst.eval, hp, UInt64.zero_add, load, hm, hb, ite_true]

/-- A store of `x` at byte `a` of block `blk`, holding the buffer `b`, with the eight bytes
inside: the block now holds `b.store a x`. -/
theorem storeF64_of {mem : Mem} {v p : Operand} {regs : Regs} {blk : Nat} {b : ByteArray}
    {a : UInt64} {x : F64} (hv : v.eval args regs = some (.f64 x))
    (hp : p.eval args regs = some (.ptr blk (0 + a))) (hm : mem[blk]? = some b)
    (hb : a.toNat + 8 ≤ b.size) :
    storeF64 mem args regs v p = some (mem.set blk (b.store a x)) := by
  simp only [storeF64, hv, hp, UInt64.zero_add, hm, hb, ite_true]

/-- A loop, proven once. The header `hdr` at block `H` sets its `phi`s to `asg i s` for the
counter `i` and state `s`, compares the counter register `ri` with `hi` into `rc`, and branches
to the body `B` or the exit `X`; the memory at the header is `mm s`. If the `phi`s on entry from
`P` give `asg lo init`, and each iteration of the body from a state satisfying the invariant `Inv`
comes back from its latch `L` with `phi` values `asg (i + 1) (body i s)` and memory
`mm (body i s)`, then execution reaches the exit with the `phi`s and memory of the state
`Loop.rangeU64 lo hi init body`. -/
theorem exec_loop {S : Type} {H B X P L ri rc : Nat} {hdr : Block} {hiOp : Operand}
    {lo hi : UInt64} {init : S} {body : UInt64 → S → S} (asg : UInt64 → S → List (Nat × Val))
    (mm : S → Mem) (Inv : S → Prop)
    (hH : f.blocks[H]? = some hdr) (hins : hdr.insts = [(rc, .icmpUlt (.reg ri) hiOp)])
    (hterm : hdr.term = .condBr (.reg rc) B X)
    (hri : ∀ R i s, setAll R (asg i s) ri = some (.i64 i))
    (hhi : ∀ R i s, hiOp.eval args (setAll R (asg i s)) = some (.i64 hi))
    {R₀ : Regs} (hentry : evalPhis args P R₀ hdr.phis = some (asg lo init)) (hinit : Inv init)
    (hpres : ∀ i s, lo ≤ i → i < hi → Inv s → Inv (body i s))
    (hbody : ∀ i s R, lo ≤ i → i < hi → Inv s → ∃ R', Exec f args
      ⟨B, H, (setAll R (asg i s)).set rc (.i1 true), mm s⟩ ⟨H, L, R', mm (body i s)⟩ ∧
      evalPhis args L R' hdr.phis = some (asg (i + 1) (body i s))) :
    ∃ R' iEnd, Exec f args ⟨H, P, R₀, mm init⟩
      ⟨X, H, (setAll R' (asg iEnd (Loop.rangeU64 lo hi init body))).set rc (.i1 false),
        mm (Loop.rangeU64 lo hi init body)⟩ := by
  -- The header's step, from any state whose `phi`s give `asg i s`.
  have hstep : ∀ prev R i s, evalPhis args prev R hdr.phis = some (asg i s) →
      step f args ⟨H, prev, R, mm s⟩ = some (.inl ⟨if i < hi then B else X, H,
        (setAll R (asg i s)).set rc (.i1 (decide (i < hi))), mm s⟩) := by
    intro prev R i s hp
    rw [step_of (s := ⟨H, prev, R, mm s⟩) hH hp (regs := (setAll R (asg i s)).set rc (.i1 (decide (i < hi))))
      (mem := mm s) (by rw [hins]; simp only [runInsts, Inst.eval, Operand.eval_reg, hri, hhi])]
    rw [hterm]
    by_cases hlt : i < hi <;> simp [Term.next, Operand.eval, Regs.set, hlt]
  -- Induction on the number of iterations left.
  suffices ∀ n i s prev R, hi.toNat - i.toNat = n → lo ≤ i → Inv s →
      evalPhis args prev R hdr.phis = some (asg i s) →
      ∃ R' iEnd, Exec f args ⟨H, prev, R, mm s⟩
        ⟨X, H, (setAll R' (asg iEnd (Loop.rangeU64 i hi s body))).set rc (.i1 false),
          mm (Loop.rangeU64 i hi s body)⟩ from
    this _ lo init P R₀ rfl (UInt64.le_refl lo) hinit hentry
  intro n
  induction n with
  | zero =>
    intro i s prev R hn _ _ hp
    have hle : hi ≤ i := UInt64.le_iff_toNat_le.mpr (by omega)
    have hnlt : ¬ i < hi := fun h => absurd hle (UInt64.not_le.mpr h)
    refine ⟨R, i, ?_⟩
    rw [Loop.rangeU64_of_le hle]
    exact Exec.single (by rw [hstep prev R i s hp]; simp [hnlt])
  | succ n ih =>
    intro i s prev R hn hlo hinv hp
    have hlt : i < hi := UInt64.lt_iff_toNat_lt.mpr (by omega)
    obtain ⟨R', hex, hp'⟩ := hbody i s R hlo hlt hinv
    have hsucc : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by have := hi.toNat_lt; have := UInt64.lt_iff_toNat_lt.mp hlt; omega)
    obtain ⟨R'', iEnd, hex'⟩ := ih (i + 1) (body i s) L R' (by omega)
      (UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hlo; omega))
      (hpres i s hlo hlt hinv) hp'
    refine ⟨R'', iEnd, ?_⟩
    rw [Loop.rangeU64_succ hlt]
    exact Exec.head (by rw [hstep prev R i s hp]; simp [hlt]) (hex.trans hex')

end

end Plato.LLVM
