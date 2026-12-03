import Plato.Buffer
import Plato.Loop

/-!
`reuse_buffer`: an array of zeros created in each step of a loop becomes a buffer carried in the
loop's state, cleared at the start of each step, so it is allocated once. See `reuse_buffer` in
`docs/TRANSFORMATIONS.md`.
-/

namespace Plato

open Lean Meta Elab Tactic

namespace PackedArray

/-- `x` with its first `m` elements set to `z`, by a loop. -/
theorem get_range_set {α : Type} [Storable α] {n : ℕ} (x : PackedArray α n) (z : α) :
    ∀ m ≤ n, ∀ k < m, (Loop.range 0 m x (fun k b => b.set k z)).get k = z := by
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro hm k hk
    rw [Loop.range_succ_hi (Nat.zero_le m)]
    by_cases h : k = m
    · subst h; exact get_set_same _ _ (by omega)
    · rw [get_set_ne _ _ h]; exact ih (by omega) k (by omega)

/-- The bytes of `0.0`. -/
theorem decode_zero_f64 : Storable.decode (Vector.replicate (Storable.size F64) 0) = F64.ofUInt64 0 :=
  rfl

/-- Clearing an array of floats element by element, `b[k] := 0.0` for each `k`, gives the zero
array. -/
theorem clear_eq_zero {n : ℕ} (x : F64Array n) :
    Loop.range 0 n x (fun k b => b.set k (F64.ofUInt64 0)) = zero F64 n :=
  ext fun k hk => by rw [get_range_set x _ n le_rfl k hk, get_zero, decode_zero_f64]

end PackedArray

/-- `reuse_buffer`: a loop whose step computes `A i q` from a fresh zero array and finishes with
`B i q`, where `out` reads the array back from `A`'s result, is the first component of a loop
that carries the array in its state, clears it at the start of each step, and keeps `A`'s array
for the next step. Exact. -/
theorem Loop.range_reuse {n : ℕ} {S R : Type} (lo hi : ℕ) (s : S) (z : F64Array n)
    (A : ℕ → S → F64Array n → R) (B : ℕ → S → R → S) (out : R → F64Array n) :
    Loop.range lo hi s (fun i q => B i q (A i q (PackedArray.zero F64 n))) =
      (Loop.range lo hi (s, z) (fun i p =>
        let w := A i p.1 (Loop.range 0 n p.2 (fun k b => b.set k (F64.ofUInt64 0)))
        (B i p.1 w, out w))).1 := by
  rw [show s = (s, z).1 from rfl, Loop.range_map Prod.fst]
  intro i x _ _
  simp only [PackedArray.clear_eq_zero]

/-- `reuse_buffer` on one loop: its step's first `let` value contains a zero array
`PackedArray.zero F64 n`, and the `let`'s type is that array type or a pair with it as a
component. -/
syntax (name := reuseBuffer) "reuse_buffer" : conv

@[tactic reuseBuffer]
def evalReuseBuffer : Tactic := fun _ => do
  let e ← instantiateMVars (← Conv.getLhs)
  let_expr Loop.range S lo hi s fn := e | throwError "reuse_buffer: not a loop"
  let .lam ni ti (.lam nq tq (.letE nw tw v b _) _) _ := fn
    | throwError "reuse_buffer: the step does not start with a let"
  let some zero := v.find? fun t => t.isAppOfArity ``PackedArray.zero 3 && !t.hasLooseBVars
    | throwError "reuse_buffer: no zero array in the step's first let"
  let n := zero.getArg! 2
  let arr ← inferType zero
  unless (← whnfR (zero.getArg! 0)) == mkConst ``F64 || (zero.getArg! 0).isConstOf ``F64 do
    throwError "reuse_buffer: the zero array is not of floats"
  -- How the array is read back from the `let`'s value.
  let out ← withLocalDecl `w .default tw fun w => do
    if ← isDefEq tw arr then return ← mkLambdaFVars #[w] w
    let_expr Prod α β := tw | throwError "reuse_buffer: the let's type does not hold the array"
    if ← isDefEq α arr then return ← mkLambdaFVars #[w] (← mkAppM ``Prod.fst #[w])
    if ← isDefEq β arr then return ← mkLambdaFVars #[w] (← mkAppM ``Prod.snd #[w])
    throwError "reuse_buffer: the let's type does not hold the array"
  let (A, B) ← withLocalDecl ni .default ti fun i => withLocalDecl nq .default tq fun q => do
    let v := v.instantiateRev #[i, q]
    let A ← withLocalDecl `z .default arr fun z => do
      mkLambdaFVars #[i, q, z] (v.replace fun t => if t == zero then some z else none)
    let B ← withLocalDecl nw .default tw fun w => do
      mkLambdaFVars #[i, q, w] (b.instantiateRev #[i, q, w])
    return (A, B)
  let pf ← mkAppOptM ``Loop.range_reuse #[n, S, tw, lo, hi, s, zero, A, B, out]
  let some (lhs, rhs) := (← inferType pf).eq? |>.map (fun (_, l, r) => (l, r))
    | throwError "reuse_buffer: internal"
  unless ← isDefEq lhs e do throwError "reuse_buffer: the step is not of the form `B (A zero)`"
  let rhs ← Core.betaReduce rhs
  Conv.updateLhs rhs (← mkExpectedTypeHint pf (← mkEq e rhs))

end Plato
