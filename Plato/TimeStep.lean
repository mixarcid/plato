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

/-- The left side of every `Limit` use: the limit operator, whatever the step. -/
def Limit.lhs : {h : ℝ // 0 < h} → Limit.α := fun _ => @HasLim0

/-- The forward replacement: the value at `h`. -/
def Limit.fwd : {h : ℝ // 0 < h} → Limit.α := fun h _ E L => E h.1 = L

/-- The backward replacement: the value at `-h`. -/
def Limit.bwd : {h : ℝ // 0 < h} → Limit.α := fun h _ E L => E (-h.1) = L

/-- `Limit` permits the forward replacement. -/
theorem Limit.ok_fwd (h : {h : ℝ // 0 < h}) : Limit.rel (Limit.lhs h) (Limit.fwd h) :=
  ⟨rfl, h.1, h.2, Or.inl rfl⟩

/-- `Limit` permits the backward replacement. -/
theorem Limit.ok_bwd (h : {h : ℝ // 0 < h}) : Limit.rel (Limit.lhs h) (Limit.bwd h) :=
  ⟨rfl, h.1, h.2, Or.inr rfl⟩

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

/-- `iterate_guard`: `g (f^[n] s)` is a loop over `(ok, s)` that applies `f` while `P` holds of the
state and clears `ok` otherwise, then `g` of its state if `ok` stays set and `g (f^[n] s)` if not.
A view then removes the fallback, and `P` is in scope where `f` is applied. Exact. -/
theorem iterate_guard {T : Type*} (P : S → Prop) [DecidablePred P] (f : S → S) (n : ℕ) (s : S)
    (g : S → T) : g (f^[n] s) =
      let r := Loop.range 0 n (true, s) (fun _ q => if P q.2 then (q.1, f q.2) else (false, q.2))
      if r.1 then g r.2 else g (f^[n] s) := by
  dsimp only
  split_ifs with h
  · rw [guard_loop_spec P f s n h]
  · rfl

section Grid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The predicate `Limit dt` leaves from a trajectory spec: positions `s.1` and velocities `s.2`
start at `p` and `v`, and for `t ≥ 0` the backward quotient of the position is the velocity and
the forward quotient of the velocity is `G` of both. -/
def GridEqs (G : E → E → E) (p v : E) (dt : ℝ) (s : (ℝ → E) × (ℝ → E)) : Prop :=
  s.1 0 = p ∧ s.2 0 = v ∧ ∀ t ≥ 0,
    (-dt)⁻¹ • (s.1 (t + -dt) - s.1 t) = s.2 t ∧ dt⁻¹ • (s.2 (t + dt) - s.2 t) = G (s.1 t) (s.2 t)

/-- One symplectic Euler step: the velocity first, then the position with the new velocity. -/
def eulerStep (G : E → E → E) (dt : ℝ) (q : E × E) : E × E :=
  let u := q.2 + dt • G q.1 q.2
  (q.1 + dt • u, u)

/-- A solution of `GridEqs` steps by `eulerStep` every `dt` from time 0 on. -/
theorem gridEqs_step {G : E → E → E} {p v : E} {dt : ℝ} (hdt : 0 < dt)
    {s : (ℝ → E) × (ℝ → E)} (hs : GridEqs G p v dt s) (t : ℝ) (ht : 0 ≤ t) :
    (s.1 (t + dt), s.2 (t + dt)) = eulerStep G dt (s.1 t, s.2 t) := by
  obtain ⟨-, -, h⟩ := hs
  have hu := (h t ht).2
  have hx := (h (t + dt) (by positivity)).1
  rw [show t + dt + -dt = t by ring] at hx
  have hne : dt ≠ 0 := hdt.ne'
  have hu' : s.2 (t + dt) = s.2 t + dt • G (s.1 t) (s.2 t) := by
    rw [← hu, smul_smul, mul_inv_cancel₀ hne, one_smul]; abel
  have hx' : s.1 (t + dt) = s.1 t + dt • s.2 (t + dt) := by
    rw [← hx, smul_smul, show dt * (-dt)⁻¹ = -1 by field_simp, neg_one_smul]; abel
  simp only [eulerStep, Prod.mk.injEq]
  exact ⟨by rw [hx', hu'], hu'⟩

/-- The grid solution of `GridEqs`: `eulerStep` iterated `⌊t / dt⌋` times from `(p, v)` for
`t ≥ 0`, and `(p - dt • v, v)` before 0. -/
noncomputable def gridSol (G : E → E → E) (p v : E) (dt : ℝ) (t : ℝ) : E × E :=
  if 0 ≤ t then (eulerStep G dt)^[⌊t / dt⌋₊] (p, v) else (p - dt • v, v)

/-- The grid solution solves `GridEqs`. -/
theorem gridSol_spec (G : E → E → E) (p v : E) {dt : ℝ} (hdt : 0 < dt) :
    GridEqs G p v dt (fun t => (gridSol G p v dt t).1, fun t => (gridSol G p v dt t).2) := by
  have hne : dt ≠ 0 := hdt.ne'
  have hfwd : ∀ t, 0 ≤ t → gridSol G p v dt (t + dt) = eulerStep G dt (gridSol G p v dt t) := by
    intro t ht
    simp only [gridSol, ht, (by positivity : 0 ≤ t + dt), ↓reduceIte]
    exact floor_steps hdt _ _ t ht
  refine ⟨by simp [gridSol], by simp [gridSol], fun t ht => ⟨?_, ?_⟩⟩
  · by_cases h1 : dt ≤ t
    · have := hfwd (t + -dt) (by linarith)
      rw [show t + -dt + dt = t by ring] at this
      simp only [this, eulerStep]
      rw [show ∀ a b : E, a - (a + b) = -b from fun a b => by abel, smul_neg, smul_smul,
        show (-dt)⁻¹ * dt = -1 by field_simp, neg_one_smul, neg_neg]
    · have h0 : ⌊t / dt⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hdt).mpr (by linarith))
      simp only [gridSol, ht, h0, Function.iterate_zero, id, (by linarith : ¬ 0 ≤ t + -dt),
        ↓reduceIte]
      rw [sub_sub_cancel_left, smul_neg, smul_smul, show (-dt)⁻¹ * dt = -1 by field_simp,
        neg_one_smul, neg_neg]
  · simp only [hfwd t ht, eulerStep]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- `grid_solution`: the trajectory chosen by `Classical.epsilon` from `GridEqs`, read at time
`n * dt`, is `eulerStep` iterated `n` times from `(p, v)`. Exact, given `0 < dt`. -/
theorem grid_solution (G : E → E → E) (p v : E) {dt : ℝ} (hdt : 0 < dt) (n : ℕ) :
    ((Classical.epsilon (GridEqs G p v dt)).1 (n * dt),
      (Classical.epsilon (GridEqs G p v dt)).2 (n * dt)) = (eulerStep G dt)^[n] (p, v) :=
  epsilon_grid (fun (s : (ℝ → E) × (ℝ → E)) t => (s.1 t, s.2 t)) hdt.le
    (fun s hs => ⟨by rw [hs.1, hs.2.1], gridEqs_step hdt hs⟩) ⟨_, gridSol_spec G p v hdt⟩ n

/-- `grid_solution` for the positions, with `GridEqs` written out so that it rewrites the
predicate as `Limit dt` leaves it. -/
theorem grid_solution_fst (G : E → E → E) (p v : E) {dt : ℝ} (hdt : 0 < dt) (n : ℕ) :
    (Classical.epsilon fun s : (ℝ → E) × (ℝ → E) => s.1 0 = p ∧ s.2 0 = v ∧ ∀ t ≥ 0,
      (-dt)⁻¹ • (s.1 (t + -dt) - s.1 t) = s.2 t ∧
        dt⁻¹ • (s.2 (t + dt) - s.2 t) = G (s.1 t) (s.2 t)).1 (n * dt) =
      ((eulerStep G dt)^[n] (p, v)).1 :=
  congrArg Prod.fst (grid_solution G p v hdt n)

end Grid

end Plato
