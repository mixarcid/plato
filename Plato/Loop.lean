import Plato.Float
import Plato.Structure

/-!
The loop functions of Base: `Loop.range` over natural numbers and `Loop.rangeU64` over `UInt64`,
with the lemmas the loop transformations use: unfolding one iteration, congruence under the
loop bounds, carrying a map through a loop, and the sum-to-loop rewrites. See "Sums and loops"
in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato.Loop

variable {S T : Type*}

/-- `go body n i s` runs `body` for the `n` indices `i, i+1, …, i+n-1` in order, threading `s`.
Structural on `n`, so it reduces by evaluation. -/
def go (body : ℕ → S → S) : ℕ → ℕ → S → S
  | 0, _, s => s
  | n + 1, i, s => go body n (i + 1) (body i s)

/-- Runs `body` for `i = lo, lo+1, …, hi-1`, threading a state from `init`. No iterations if
`lo ≥ hi`. -/
def range (lo hi : ℕ) (init : S) (body : ℕ → S → S) : S := go body (hi - lo) lo init

theorem go_succ_last (body : ℕ → S → S) (n i : ℕ) (s : S) :
    go body (n + 1) i s = body (i + n) (go body n i s) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih => rw [go, ih, go]; congr 1; omega

theorem go_congr {body body' : ℕ → S → S} (n i : ℕ) (s : S)
    (h : ∀ k s, i ≤ k → k < i + n → body k s = body' k s) : go body n i s = go body' n i s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [go, go, h i s le_rfl (by omega)]
    exact ih _ _ fun k s h1 h2 => h k s (by omega) (by omega)

theorem go_map (g : T → S) {body : ℕ → S → S} {body' : ℕ → T → T} (n i : ℕ) (a : T)
    (h : ∀ k x, i ≤ k → k < i + n → body k (g x) = g (body' k x)) :
    go body n i (g a) = g (go body' n i a) := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    rw [go, go, h i a le_rfl (by omega)]
    exact ih _ _ fun k s h1 h2 => h k s (by omega) (by omega)

/-- With no indices left, the loop returns its state. -/
theorem range_of_le {lo hi : ℕ} (h : hi ≤ lo) (init : S) (body : ℕ → S → S) :
    range lo hi init body = init := by
  simp [range, Nat.sub_eq_zero_of_le h, go]

/-- One iteration at the front: the loop from `lo` runs `body lo` and continues from `lo + 1`. -/
theorem range_succ {lo hi : ℕ} (h : lo < hi) (init : S) (body : ℕ → S → S) :
    range lo hi init body = range (lo + 1) hi (body lo init) body := by
  unfold range
  obtain ⟨n, hn⟩ : ∃ n, hi - lo = n + 1 := ⟨hi - lo - 1, by omega⟩
  rw [hn, go, show hi - (lo + 1) = n by omega]

/-- One iteration at the back: the loop to `hi + 1` is the loop to `hi`, then `body hi`. -/
theorem range_succ_hi {lo hi : ℕ} (h : lo ≤ hi) (init : S) (body : ℕ → S → S) :
    range lo (hi + 1) init body = body hi (range lo hi init body) := by
  unfold range
  rw [show hi + 1 - lo = (hi - lo) + 1 by omega, go_succ_last, show lo + (hi - lo) = hi by omega]

/-- Bodies that agree on the indices the loop visits give the same loop. -/
theorem range_congr {lo hi : ℕ} {init : S} {body body' : ℕ → S → S}
    (h : ∀ i s, lo ≤ i → i < hi → body i s = body' i s) :
    range lo hi init body = range lo hi init body' :=
  go_congr _ _ _ fun k s h1 h2 => h k s h1 (by omega)

/-- A map `g` commutes with a loop whose body commutes with it: if `body i (g x) = g (body' i x)`
on the visited indices, then `range lo hi (g a) body = g (range lo hi a body')`. -/
theorem range_map (g : T → S) {lo hi : ℕ} (a : T) {body : ℕ → S → S} {body' : ℕ → T → T}
    (h : ∀ i x, lo ≤ i → i < hi → body i (g x) = g (body' i x)) :
    range lo hi (g a) body = g (range lo hi a body') :=
  go_map g _ _ _ fun k x h1 h2 => h k x h1 (by omega)

/-- A sum over `Finset.Ico lo hi` is a loop from `lo` to `hi` that adds each term. -/
theorem sum_Ico_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (lo hi : ℕ) :
    ∑ k ∈ Finset.Ico lo hi, f k = range lo hi 0 (fun k acc => acc + f k) := by
  induction hi with
  | zero => simp [range_of_le]
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · rw [Finset.sum_Ico_succ_top h, ih, range_succ_hi h]
    · rw [Finset.Ico_eq_empty (by omega), range_of_le (by omega), Finset.sum_empty]

/-- `sum_to_loop`: a sum over `Fin N` whose terms use the index only as a natural number becomes
a loop from 0 to `N` with an accumulator. Exact. -/
theorem sum_to_loop {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ i : Fin N, f ↑i = range 0 N 0 (fun i acc => acc + f i) := by
  rw [Fin.sum_univ_eq_sum_range f N, Finset.range_eq_Ico, sum_Ico_eq_range]

/-- `filtered_sum_to_bounds`: a sum over the `j : Fin N` with `i < j` becomes a loop from
`i + 1` to `N`, with no test in the body. Exact. -/
theorem filtered_sum_to_bounds {M : Type*} [AddCommMonoid M] {N : ℕ} (i : Fin N) (f : ℕ → M) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), f ↑j =
      range (↑i + 1) N 0 (fun j acc => acc + f j) := by
  simp only [Finset.sum_filter, Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) < j then f j else 0) N, ← Finset.sum_filter,
    ← sum_Ico_eq_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- `accumulator_thread`: an inner loop that sums from 0 and is then added to `a` instead starts
from `a`. Exact over an additive monoid; it reassociates the additions, so it runs over ℝ. -/
theorem accumulator_thread {M : Type*} [AddCommMonoid M] (a : M) (lo hi : ℕ) (f : ℕ → M) :
    a + range lo hi 0 (fun j acc => acc + f j) = range lo hi a (fun j acc => acc + f j) := by
  have key : ∀ n i b, a + go (fun j acc => acc + f j) n i b = go (fun j acc => acc + f j) n i (a + b) := by
    intro n
    induction n with
    | zero => intro i b; rfl
    | succ n ih => intro i b; rw [go, go, ih, add_assoc]
  rw [range, range, key, add_zero]

/-- `range_pair`: two loops over the same indices are one loop over the pair of their states.
Exact. -/
theorem range_pair {S T : Type*} (lo hi : ℕ) (a : S) (b : T) (f : ℕ → S → S) (g : ℕ → T → T) :
    (range lo hi a f, range lo hi b g) = range lo hi (a, b) (fun i p => (f i p.1, g i p.2)) := by
  induction hi with
  | zero => rw [range_of_le (Nat.zero_le _), range_of_le (Nat.zero_le _), range_of_le (Nat.zero_le _)]
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · rw [range_succ_hi h, range_succ_hi h, range_succ_hi h, ← ih]
    · rw [range_of_le (by omega), range_of_le (by omega), range_of_le (by omega)]

/-- A loop that `and`s a test into a flag is the flag and the test at every index. -/
theorem range_and (lo hi : ℕ) (b : Bool) (q : ℕ → Bool) :
    range lo hi b (fun j b => b && q j) = (b && decide (∀ j, lo ≤ j → j < hi → q j = true)) := by
  induction hi with
  | zero => rw [range_of_le (Nat.zero_le _)]; simp
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · rw [range_succ_hi h, ih, Bool.and_assoc]
      congr 1
      by_cases hq : q hi = true
      · simp only [hq, Bool.and_true]
        apply Bool.decide_congr
        refine ⟨fun h1 j hj1 hj2 => ?_, fun h1 j hj1 hj2 => h1 j hj1 (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj2 with h3 | h3
        · exact h1 j hj1 h3
        · exact h3 ▸ hq
      · simp only [Bool.not_eq_true] at hq
        simp only [hq, Bool.and_false, Bool.false_eq, decide_eq_false_iff_not]
        intro h1; have := h1 hi h (by omega); simp_all
    · rw [range_of_le (by omega)]
      have hv : ∀ j, lo ≤ j → j < hi + 1 → q j = true := fun j h1 h2 => absurd h2 (by omega)
      rw [decide_eq_true hv, Bool.and_true]

/-- `forall_pairs_loop`: a test over the pairs `i < j` of `Fin N` is a nested loop that `and`s
it into a flag, inner loop from `i + 1`. Exact. -/
theorem forall_pairs_loop (N : ℕ) (p : ℕ → ℕ → Bool) :
    (∀ i j : Fin N, i < j → p i j = true) ↔
      range 0 N true (fun i b => range (i + 1) N b (fun j b => b && p i j)) = true := by
  rw [range_congr (body' := fun i b => b && decide (∀ j, i + 1 ≤ j → j < N → p i j = true))
    (fun i b _ _ => range_and _ _ _ _), range_and, Bool.true_and, decide_eq_true_eq]
  simp only [decide_eq_true_eq]
  constructor
  · intro h i _ hi j hj1 hj2
    exact h ⟨i, hi⟩ ⟨j, hj2⟩ (Fin.mk_lt_mk.2 (by omega))
  · intro h i j hij
    exact h i (Nat.zero_le _) i.2 j (by have := Fin.lt_def.1 hij; omega) j.2

/-- `guard_flag`: a loop that stops stepping once a test fails, `if P s then (ok, f s) else
(false, s)`, and the loop that keeps stepping and `and`s the test into the flag, `(ok && P s, f s)`,
end with the same flag, and with the same state when the flag is true. -/
theorem range_guard_flag (lo hi : ℕ) (b : Bool) (s : S) (P : S → Bool)
    [d : ∀ x : S, Decidable (P x = true)] (f : ℕ → S → S) :
    (range lo hi (b, s) (fun i q => if P q.2 = true then (q.1, f i q.2) else (false, q.2))).1 =
        (range lo hi (b, s) (fun i q => (q.1 && P q.2, f i q.2))).1 ∧
      ((range lo hi (b, s) (fun i q => (q.1 && P q.2, f i q.2))).1 = true →
        range lo hi (b, s) (fun i q => if P q.2 = true then (q.1, f i q.2) else (false, q.2)) =
          range lo hi (b, s) (fun i q => (q.1 && P q.2, f i q.2))) := by
  induction hi with
  | zero => simp only [range_of_le (Nat.zero_le _), implies_true, and_self]
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · rw [range_succ_hi h, range_succ_hi h]
      obtain ⟨h1, h2⟩ := ih
      generalize range lo hi _ _ = a at h1 h2 ⊢
      generalize range lo hi _ _ = c at h1 h2 ⊢
      by_cases hc : c.1 = true
      · obtain rfl := h2 hc
        by_cases hp : P a.2 = true
        · simp [hp]
        · simp [hp, hc]
      · have ha : a.1 = false := by simpa [hc] using h1
        constructor
        · split <;> simp [ha, hc]
        · simp [hc]
    · rw [range_of_le (by omega), range_of_le (by omega)]
      exact ⟨rfl, fun _ => rfl⟩

/-- A view that ignores the state when the flag is false reads the two loops of
`range_guard_flag` alike. -/
theorem view_guard_flag {T : Type*} (V : Bool × S → T) (hV : ∀ s s', V (false, s) = V (false, s'))
    {A B : Bool × S} (h : A.1 = B.1 ∧ (B.1 = true → A = B)) : V A = V B := by
  obtain ⟨a, x⟩ := A
  obtain ⟨c, y⟩ := B
  obtain ⟨h1, h2⟩ := h
  cases c
  · simp only at h1; subst h1; exact hV x y
  · exact congrArg V (h2 rfl)

/-- Runs `body` for `i = lo, lo+1, …, hi-1` as `UInt64` values, threading a state. Defined
through `range` on the natural-number values, so no counter ever wraps. -/
def rangeU64 (lo hi : UInt64) (init : S) (body : UInt64 → S → S) : S :=
  range lo.toNat hi.toNat init (fun i s => body i.toUInt64 s)

/-- With no indices left, the `UInt64` loop returns its state. -/
theorem rangeU64_of_le {lo hi : UInt64} (h : hi ≤ lo) (init : S) (body : UInt64 → S → S) :
    rangeU64 lo hi init body = init :=
  range_of_le (UInt64.le_iff_toNat_le.mp h) _ _

/-- One iteration of the `UInt64` loop at the front. -/
theorem rangeU64_succ {lo hi : UInt64} (h : lo < hi) (init : S) (body : UInt64 → S → S) :
    rangeU64 lo hi init body = rangeU64 (lo + 1) hi (body lo init) body := by
  have h' := UInt64.lt_iff_toNat_lt.mp h
  have hlt : lo.toNat + 1 < 2 ^ 64 := by have := hi.toNat_lt; omega
  unfold rangeU64
  rw [range_succ h', UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt hlt]
  rw [show lo.toNat.toUInt64 = lo from UInt64.ofNat_toNat]

/-- A property kept by every iteration holds of the `UInt64` loop's result. -/
theorem rangeU64_inv (P : S → Prop) {lo hi : UInt64} {init : S} {body : UInt64 → S → S}
    (h0 : P init) (h : ∀ i s, P s → P (body i s)) : P (rangeU64 lo hi init body) := by
  have key : ∀ n i s, P s → P (go (fun i s => body i.toUInt64 s) n i s) := by
    intro n
    induction n with
    | zero => intro _ _ hs; exact hs
    | succ n ih => intro i s hs; exact ih _ _ (h _ _ hs)
  exact key _ _ _ h0

/-- A loop over natural numbers below `2^64` is the `UInt64` loop on the converted bounds, with the
body reading its counter back as a natural number. -/
theorem range_eq_rangeU64 {lo hi : ℕ} (hlo : lo ≤ hi) (h : hi < 2 ^ 64) (init : S)
    (body : ℕ → S → S) :
    range lo hi init body = rangeU64 lo.toUInt64 hi.toUInt64 init (fun i s => body i.toNat s) := by
  unfold rangeU64
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]
  apply range_congr
  intro i s _ h2
  show body i s = body i.toUInt64.toNat s
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

end Plato.Loop

namespace Plato

open Lean Meta Simp Elab Tactic Conv

/-- Replaces every `↑x` (`Fin.val x`) in `e` by `k`. Returns `none` if `x` is still used another
way, since the loop index is only a natural number. -/
def abstractFinVal (e x k : Expr) : Option Expr :=
  let e' := e.replace fun t => if t.isAppOfArity ``Fin.val 2 && t.appArg! == x then some k else none
  if e'.containsFVar x.fvarId! then none else some e'

/-- `sum_to_loop` and `filtered_sum_to_bounds` as one simproc: a sum `∑ i : Fin N, t` or
`∑ j with i < j, t` whose term uses its index only as `↑i` becomes a `Loop.range` with an
accumulator. Exact. The lemmas take the term as a function of `↑i`, which `simp` cannot find by
matching, so the simproc abstracts it. -/
simproc_decl sumToLoop (Finset.sum _ _) := fun e => do
  let_expr Finset.sum ι M inst s f := e | return .continue
  let_expr Fin N := ι | return .continue
  let .lam n _ _ _ := f | return .continue
  let g? ← withLocalDecl n .default ι fun x => withLocalDecl `k .default (mkConst ``Nat) fun k => do
    let some b := abstractFinVal (f.beta #[x]) x k | return none
    return some (← mkLambdaFVars #[k] b)
  let some g := g? | return .continue
  let pf ← if s.isAppOfArity ``Finset.univ 2 then
      mkAppOptM ``Loop.sum_to_loop #[M, inst, N, g]
    else
      let_expr Finset.filter _ p _ t := s | return .continue
      unless t.isAppOfArity ``Finset.univ 2 do return .continue
      let .lam _ _ (.app (.app lt i) (.bvar 0)) _ := p | return .continue
      unless lt.isAppOf ``LT.lt && !i.hasLooseBVars do return .continue
      mkAppOptM ``Loop.filtered_sum_to_bounds #[M, inst, N, i, g]
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := ← Core.betaReduce rhs, proof? := ← mkExpectedTypeHint pf (← mkEq e rhs) }

/-- `forall_pairs_loop` as a simproc: a test `∀ i j : Fin N, i < j → t = true` whose term uses
its indices only as `↑i`, `↑j` becomes a nested loop that `and`s `t` into a flag. Exact. -/
simproc_decl forallPairsToLoop (∀ _ _, _ < _ → _ = true) := fun e => do
  let .forallE n₁ ι (.forallE n₂ ι' (.forallE _ lt (.app (.app (.app (.const ``Eq _) _) t) tr) _) _) _ := e
    | return .continue
  unless tr.isConstOf ``Bool.true && ι == ι' do return .continue
  let_expr Fin N := ι | return .continue
  -- `t` sits under the binder of the hypothesis `i < j`, which it may not use.
  unless lt.isAppOf ``LT.lt && !t.hasLooseBVar 0 do return .continue
  let t := t.lowerLooseBVars 1 1
  let p? ← withLocalDecl n₁ .default ι fun x => withLocalDecl n₂ .default ι fun y =>
    withLocalDecl `k .default (mkConst ``Nat) fun k => withLocalDecl `l .default (mkConst ``Nat) fun l => do
      let t := t.instantiateRev #[x, y]
      let some t := abstractFinVal t x k | return none
      let some t := abstractFinVal t y l | return none
      return some (← mkLambdaFVars #[k, l] t)
  let some p := p? | return .continue
  let pf ← mkAppM ``Loop.forall_pairs_loop #[N, p]
  let some (_, rhs) := (← inferType pf).iff? | return .continue
  let rhs ← Core.betaReduce rhs
  let eqTy ← mkEq e rhs
  unless ← isDefEq (← inferType pf) (← mkAppM ``Iff #[e, rhs]) do return .continue
  return .visit { expr := rhs, proof? := ← mkExpectedTypeHint (← mkAppM ``propext #[pf]) eqTy }

/-- Whether `e` is a value of a real or float type. -/
def isNumValue (e : Expr) : MetaM Bool := do
  let ty ← whnfR (← inferType e)
  return ty == mkConst ``Real || ty.isAppOfArity ``Flt 2

/-- `hoist_invariant` on one loop `Loop.range lo hi init body`: the `let`s at the top of the body
whose values do not depend on the loop's variables, and then the largest real or float subterms
that do not, become `let`s outside the loop. -/
partial def hoistOne (S lo hi init body : Expr) : MetaM Expr := do
  let .lam n₁ t₁ (.lam n₂ t₂ _ _) _ := body | return mkAppN (mkConst ``Loop.range [← getDecLevel S]) #[S, lo, hi, init, body]
  withLocalDecl n₁ .default t₁ fun j => withLocalDecl n₂ .default t₂ fun acc => do
    let rec go (b : Expr) (kept hoisted : Array Expr) : MetaM Expr := do
      match b with
      | .letE n ty v b' _ =>
        withLetDecl n ty v fun x => do
          let local_ := #[j, acc] ++ kept
          if local_.any (fun y => v.containsFVar y.fvarId!) then go (b'.instantiate1 x) (kept.push x) hoisted
          else go (b'.instantiate1 x) kept (hoisted.push x)
      | _ =>
        let inner ← mkLetFVars kept b
        -- The largest invariant real or float subterms, in order of appearance.
        let cands ← IO.mkRef (#[] : Array Expr)
        let rec find (t : Expr) : MetaM Unit := do
          -- Nested, since `(← …)` in a condition runs before the condition is tested.
          if !t.hasLooseBVars && !t.containsFVar j.fvarId! && !t.containsFVar acc.fvarId! then
            if (← Plato.letCandidate t) then
              if (← isNumValue t) then
                unless (← cands.get).contains t do cands.modify (·.push t)
                return
          match t with
          | .app f a => find f; find a
          | .lam _ _ b _ | .letE _ _ _ b _ => find b
          | .mdata _ b => find b
          | _ => pure ()
        let rec findLets (t : Expr) : MetaM Unit := do
          match t with
          | .letE _ _ v b _ => find v; findLets b
          | _ => find t
        findLets inner
        let rec bind (cs : List Expr) (k : Nat) (vars : Array Expr) (inner : Expr) : MetaM Expr := do
          match cs with
          | [] =>
            let loop := mkAppN (mkConst ``Loop.range [← getDecLevel S])
              #[S, lo, hi, init, ← mkLambdaFVars #[j, acc] inner]
            mkLetFVars (hoisted ++ vars) loop
          | c :: rest =>
            withLetDecl (.mkSimple s!"c{k}") (← inferType c) c fun x =>
              bind rest (k + 1) (vars.push x) (inner.replace fun t => if t == c then some x else none)
        bind (← cands.get).toList 0 #[] inner
    go (body.beta #[j, acc]) #[] #[]

/-- Applies `hoistOne` to every `Loop.range` in `e`, inner loops first. -/
partial def hoistAll (e : Expr) : MetaM Expr := do
  match e with
  | .lam n ty b bi =>
    withLocalDecl n bi ty fun x => do mkLambdaFVars #[x] (← hoistAll (b.instantiate1 x))
  | .letE n ty v b _ =>
    let v ← hoistAll v
    withLetDecl n ty v fun x => do mkLetFVars #[x] (← hoistAll (b.instantiate1 x))
  | .mdata _ b => hoistAll b
  | .app .. =>
    let args ← e.getAppArgs.mapM hoistAll
    if e.isAppOfArity ``Loop.range 5 then hoistOne args[0]! args[1]! args[2]! args[3]! args[4]!
    else return mkAppN e.getAppFn args
  | _ => return e

/-- `hoist_invariant`: in every loop, the `let`s and the largest real or float subterms of the
body that do not depend on the loop's variables are computed once, before the loop. The result
is equal by zeta reduction, so the proof is `rfl`. Exact. -/
elab "hoist_invariant" : conv => do
  changeLhs (← hoistAll (← instantiateMVars (← getLhs)))

end Plato
