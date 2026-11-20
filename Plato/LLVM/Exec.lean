import Plato.LLVM.Semantics
import Plato.Loop

/-!
Reasoning about executions of the LLVM semantics. `Exec s t` says execution goes from state `s`
to state `t` by whole blocks. `run_of_exec` turns an execution that ends in a `ret` into the
function's meaning, and `exec_loop` proves a loop correct once, by induction: the translator's
proofs instantiate it with the loop's header and a proof for one iteration of its body.
-/

namespace Plato.LLVM

noncomputable section

variable {f : Func} {mem : Mem} {args : List Val}

/-- Execution goes from state `s` to state `t` by zero or more blocks. -/
def Exec (f : Func) (mem : Mem) (args : List Val) : State → State → Prop :=
  Relation.ReflTransGen fun s t => step f mem args s = some (.inl t)

/-- A register operand is the register's value. -/
@[simp] theorem Operand.eval_reg {regs : Regs} (n : Nat) : (Operand.reg n).eval args regs = regs n := rfl

/-- No blocks. -/
theorem Exec.refl (s : State) : Exec f mem args s s := Relation.ReflTransGen.refl

/-- One block. -/
theorem Exec.single {s t : State} (h : step f mem args s = some (.inl t)) : Exec f mem args s t :=
  Relation.ReflTransGen.single h

/-- One block, then more. -/
theorem Exec.head {s t u : State} (h : step f mem args s = some (.inl t))
    (h' : Exec f mem args t u) : Exec f mem args s u :=
  Relation.ReflTransGen.head h h'

/-- Executions compose. -/
theorem Exec.trans {s t u : State} (h : Exec f mem args s t) (h' : Exec f mem args t u) :
    Exec f mem args s u :=
  Relation.ReflTransGen.trans h h'

/-- A budget that returns a value still returns it with more budget. -/
theorem runFor_mono {n : Nat} {s : State} {v : Val} (h : runFor f mem args n s = some v) (k : Nat) :
    runFor f mem args (n + k) s = some v := by
  induction n generalizing s with
  | zero => simp [runFor] at h
  | succ n ih =>
    rw [Nat.add_right_comm]
    unfold runFor at h ⊢
    split at h
    · simp_all
    · rename_i s' _; simp_all [ih h]
    · simp at h

/-- Two budgets that both return give the same value. -/
theorem call_det {n m : Nat} {v w : Val} (h : call f mem args n = some v)
    (h' : call f mem args m = some w) : v = w := by
  have := runFor_mono h m
  have := runFor_mono h' n
  rw [Nat.add_comm] at this
  simp_all [call]

/-- `run` is the value of any budget that returns. -/
theorem run_eq_of_call {n : Nat} {v : Val} (h : call f mem args n = some v) : run f mem args = some v := by
  have hex : ∃ v n, call f mem args n = some v := ⟨v, n, h⟩
  rw [run, dite_eq_left hex]
  obtain ⟨n', h'⟩ := Classical.choose_spec hex
  rw [call_det h' h]

/-- An execution that reaches a block returning `v` returns `v` for some budget. -/
theorem runFor_of_exec {s t : State} {v : Val} (h : Exec f mem args s t)
    (hret : step f mem args t = some (.inr v)) : ∃ n, runFor f mem args n s = some v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, by simp [runFor, hret]⟩
  | head hst _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp [runFor, hst, hn]⟩

/-- The meaning of a function, from an execution from the start to a block returning `v`. -/
theorem run_of_exec {t : State} {v : Val} (h : Exec f mem args initState t)
    (hret : step f mem args t = some (.inr v)) : run f mem args = some v := by
  obtain ⟨n, hn⟩ := runFor_of_exec h hret
  exact run_eq_of_call hn

/-- A block's step from its parts: the `phi` values, the registers after its instructions, and
what its terminator does with them. -/
theorem step_of {s : State} {b : Block} {vs : List (Nat × Val)} {regs : Regs}
    (hb : f.blocks[s.cur]? = some b) (hphi : evalPhis args s.prev s.regs b.phis = some vs)
    (hins : runInsts mem args b.insts (setAll s.regs vs) = some regs) :
    step f mem args s = b.term.next args s.cur regs := by
  simp only [step, hb, hphi, hins]

/-- Running instructions one at a time. -/
theorem runInsts_cons {d : Nat} {i : Inst} {rest : List (Nat × Inst)} {regs : Regs} {v : Val}
    (h : i.eval mem args regs = some v) :
    runInsts mem args ((d, i) :: rest) regs = runInsts mem args rest (regs.set d v) := by
  simp only [runInsts, h]

/-- A load at byte `a` of block `blk`, holding the buffer `b`, with the eight bytes inside. -/
theorem eval_loadF64 {p : Operand} {regs : Regs} {blk : Nat} {b : ByteArray} {a : UInt64}
    (hp : p.eval args regs = some (.ptr blk (0 + a))) (hm : mem blk = some b)
    (hb : a.toNat + 8 ≤ b.size) :
    (Inst.loadF64 p).eval mem args regs = some (.f64 (b.load F64 a)) := by
  simp only [Inst.eval, hp, UInt64.zero_add, load, hm, hb, ite_true]

/-- A loop, proven once. The header `hdr` at block `H` sets its `phi`s to `asg i s` for the
counter `i` and state `s`, compares the counter register `ri` with `hi` into `rc`, and branches
to the body `B` or the exit `X`. If the `phi`s on entry from `P` give `asg lo init`, and each
iteration of the body comes back from its latch `L` with `phi` values `asg (i + 1) (body i s)`,
then execution reaches the exit with the `phi`s set for the state `Loop.rangeU64 lo hi init body`. -/
theorem exec_loop {S : Type} {H B X P L ri rc : Nat} {hdr : Block} {hiOp : Operand}
    {lo hi : UInt64} {init : S} {body : UInt64 → S → S} (asg : UInt64 → S → List (Nat × Val))
    (hH : f.blocks[H]? = some hdr) (hins : hdr.insts = [(rc, .icmpUlt (.reg ri) hiOp)])
    (hterm : hdr.term = .condBr (.reg rc) B X)
    (hri : ∀ R i s, setAll R (asg i s) ri = some (.i64 i))
    (hhi : ∀ R i s, hiOp.eval args (setAll R (asg i s)) = some (.i64 hi))
    {R₀ : Regs} (hentry : evalPhis args P R₀ hdr.phis = some (asg lo init))
    (hbody : ∀ i s R, lo ≤ i → i < hi → ∃ R', Exec f mem args
      ⟨B, H, (setAll R (asg i s)).set rc (.i1 true)⟩ ⟨H, L, R'⟩ ∧
      evalPhis args L R' hdr.phis = some (asg (i + 1) (body i s))) :
    ∃ R' iEnd, Exec f mem args ⟨H, P, R₀⟩
      ⟨X, H, (setAll R' (asg iEnd (Loop.rangeU64 lo hi init body))).set rc (.i1 false)⟩ := by
  -- The header's step, from any state whose `phi`s give `asg i s`.
  have hstep : ∀ prev R i s, evalPhis args prev R hdr.phis = some (asg i s) →
      step f mem args ⟨H, prev, R⟩ = some (.inl ⟨if i < hi then B else X, H,
        (setAll R (asg i s)).set rc (.i1 (decide (i < hi)))⟩) := by
    intro prev R i s hp
    rw [step_of (s := ⟨H, prev, R⟩) hH hp (regs := (setAll R (asg i s)).set rc (.i1 (decide (i < hi))))
      (by rw [hins]; simp only [runInsts, Inst.eval, Operand.eval_reg, hri, hhi])]
    rw [hterm]
    by_cases hlt : i < hi <;> simp [Term.next, Operand.eval, Regs.set, hlt]
  -- Induction on the number of iterations left.
  suffices ∀ n i s prev R, hi.toNat - i.toNat = n → lo ≤ i →
      evalPhis args prev R hdr.phis = some (asg i s) →
      ∃ R' iEnd, Exec f mem args ⟨H, prev, R⟩
        ⟨X, H, (setAll R' (asg iEnd (Loop.rangeU64 i hi s body))).set rc (.i1 false)⟩ from
    this _ lo init P R₀ rfl (UInt64.le_refl lo) hentry
  intro n
  induction n with
  | zero =>
    intro i s prev R hn _ hp
    have hle : hi ≤ i := UInt64.le_iff_toNat_le.mpr (by omega)
    have hnlt : ¬ i < hi := fun h => absurd hle (UInt64.not_le.mpr h)
    refine ⟨R, i, ?_⟩
    rw [Loop.rangeU64_of_le hle]
    exact Exec.single (by rw [hstep prev R i s hp]; simp [hnlt])
  | succ n ih =>
    intro i s prev R hn hlo hp
    have hlt : i < hi := UInt64.lt_iff_toNat_lt.mpr (by omega)
    obtain ⟨R', hex, hp'⟩ := hbody i s R hlo hlt
    have hsucc : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by have := hi.toNat_lt; have := UInt64.lt_iff_toNat_lt.mp hlt; omega)
    obtain ⟨R'', iEnd, hex'⟩ := ih (i + 1) (body i s) L R' (by omega)
      (UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hlo; omega)) hp'
    refine ⟨R'', iEnd, ?_⟩
    rw [Loop.rangeU64_succ hlt]
    exact Exec.head (by rw [hstep prev R i s hp]; simp [hlt]) (hex.trans hex')

end

end Plato.LLVM
