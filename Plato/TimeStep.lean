import Plato.Loop

/-!
Time stepping: a spec-only trajectory, `Classical.epsilon` of a predicate of step equations, read
on the time grid `n * dt`, is an iterated step function, and an iterated step is a loop. See "Time
stepping" in `docs/SPEC.md`.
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

end Plato
