import Plato.Loop
import Plato.Certificate

/-!
Time stepping: a spec-only trajectory, `Classical.epsilon` of a predicate of step equations, read
on the time grid `n * dt`, is an iterated step function, and an iterated step is a loop. See "Time
stepping" in `docs/SPEC.md`. Also the limit operator `HasLim0`, the approximation rule `Limit` on it,
and `iterate_guard`, which stops an iteration where a condition fails.
-/

namespace Plato

variable {S : Type*}

/-- A function of time that steps by `step` every `dt` from time 0 on, starting at `s₀`, is
`step^[n] s₀` at time `n * dt`. -/
theorem grid_of_step {dt : ℝ} {step : S → S} {s₀ : S} {s : ℝ → S} (h0 : s 0 = s₀)
    (hs : ∀ t ≥ 0, s (t + dt) = step (s t)) (hdt : 0 ≤ dt) (n : ℕ) :
    s (n * dt) = step^[n] s₀ := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, ← hs _ (by positivity)]
    push_cast; ring_nf

/-- `grid_solution`: if every solution `s` of `P`, read as a function of time by `ev s`, starts at
`s₀` and steps by `step` every `dt`, and some solution exists, then `Classical.epsilon P` read at
time `n * dt` is `step^[n] s₀`. `ev` lets a solution be, for example, a pair of functions. Exact. -/
theorem epsilon_grid {X : Type*} [Nonempty X] {P : X → Prop} (ev : X → ℝ → S) {dt : ℝ}
    {step : S → S} {s₀ : S} (hdt : 0 ≤ dt)
    (hP : ∀ s, P s → ev s 0 = s₀ ∧ ∀ t ≥ 0, ev s (t + dt) = step (ev s t))
    (hex : ∃ s, P s) (n : ℕ) :
    ev (Classical.epsilon P) (n * dt) = step^[n] s₀ := by
  obtain ⟨h0, hs⟩ := hP _ (Classical.epsilon_spec hex)
  exact grid_of_step h0 hs hdt n

/-- The function of time that holds `s₀` on `[0, dt)` and steps by `step` every `dt`:
`step^[⌊t / dt⌋₊] s₀`. It steps by `step` from every time `t ≥ 0`. -/
theorem floor_steps {dt : ℝ} (hdt : 0 < dt) (step : S → S) (s₀ : S) (t : ℝ) (ht : 0 ≤ t) :
    step^[⌊(t + dt) / dt⌋₊] s₀ = step (step^[⌊t / dt⌋₊] s₀) := by
  have : (t + dt) / dt = t / dt + 1 := by field_simp
  rw [this, Nat.floor_add_one (by positivity), Function.iterate_succ_apply']

/-- `iterate_to_loop`: `n` applications of `step` are a loop from 0 to `n`. Exact. -/
theorem iterate_to_loop (step : S → S) (n : ℕ) (s : S) :
    step^[n] s = Loop.range 0 n s (fun _ => step) := by
  induction n with
  | zero => simp [Loop.range_of_le]
  | succ n ih => rw [Function.iterate_succ_apply', ih, Loop.range_succ_hi (Nat.zero_le n)]

open Filter Topology in
/-- `E h` tends to `L` as `h` tends to 0, `h ≠ 0`. Derivatives are stated with it so that the
`Limit` rule can name the operator. -/
def HasLim0 {n : ℕ} (E : ℝ → EuclideanSpace ℝ (Fin n)) (L : EuclideanSpace ℝ (Fin n)) : Prop :=
  Tendsto E (𝓝[≠] 0) (𝓝 L)

/-- `slope_limit`: `HasDerivAt f L t` is `HasLim0 (fun h => h⁻¹ • (f (t + h) - f t)) L`. Exact. -/
theorem slope_limit {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n)) (L : EuclideanSpace ℝ (Fin n))
    (t : ℝ) : HasDerivAt f L t ↔ HasLim0 (fun h => h⁻¹ • (f (t + h) - f t)) L :=
  hasDerivAt_iff_tendsto_slope_zero

/-- The approximation `Limit`: a limit as `h → 0` is replaced by the value at `h` or at `-h`, for
some `h > 0`. The rule relates the operators, not propositions: any two propositions are related
by some convergence statement and its value at a point. -/
def Limit : Rule where
  name := "Limit"
  α := (n : ℕ) → (ℝ → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → Prop
  rel A B := A = @HasLim0 ∧ ∃ h > 0, B = (fun _ E L => E h = L) ∨ B = (fun _ E L => E (-h) = L)

/-- The guarded iteration in `iterate_guard`: if the flag is set, the state is `f^[n] s`. -/
theorem guard_loop_spec (P : S → Prop) [DecidablePred P] (f : S → S) (s : S) (n : ℕ)
    (h : (Loop.range 0 n (true, s) fun _ q => if P q.2 then (q.1, f q.2) else (false, q.2)).1) :
    (Loop.range 0 n (true, s) fun _ q => if P q.2 then (q.1, f q.2) else (false, q.2)).2 =
      f^[n] s := by
  induction n with
  | zero => simp [Loop.range_of_le]
  | succ n ih =>
    rw [Loop.range_succ_hi (Nat.zero_le n)] at h ⊢
    split_ifs at h ⊢ with hp
    rw [Function.iterate_succ_apply', ih h]

/-- `iterate_guard`: `f^[n] s` is a loop over `(ok, s)` that applies `f` while `P` holds of the
state and clears `ok` otherwise, returning its state if `ok` stays set and `f^[n] s` if not. A
view then removes the fallback, and `P` is in scope where `f` is applied. Exact. -/
theorem iterate_guard (P : S → Prop) [DecidablePred P] (f : S → S) (n : ℕ) (s : S) :
    f^[n] s =
      let r := Loop.range 0 n (true, s) (fun _ q => if P q.2 then (q.1, f q.2) else (false, q.2))
      if r.1 then r.2 else f^[n] s := by
  dsimp only
  split_ifs with h
  · exact (guard_loop_spec P f s n h).symm
  · rfl

end Plato
