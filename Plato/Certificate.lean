import Plato.Float

/-!
Certificates: the record of how a compiled function was obtained from its spec.

A certificate is a chain of steps between two values of one type. Each step is either a
kernel-checked equality or one use of a named approximation rule at a recorded place.
See "How an approximation is recorded" in `docs/SPEC.md`.
-/

namespace Plato

/-- An approximation rule: a named relation saying which values may replace which. -/
structure Rule where
  /-- The name shown in the trust report and checked against a compilation's allowed rules. -/
  name : String
  /-- The type of the values the rule relates. -/
  α : Type
  /-- `rel a b` holds when the rule permits replacing `a` by `b`. -/
  rel : α → α → Prop

/-- One use of rule `R`: `before` is `ctx lhs` and `after` is `ctx rhs`, where `lhs` and `rhs` are
functions of the variables in scope at the place of use (type `γ`), related by `R` pointwise. -/
structure ApproxStep (R : Rule) {β : Type} (before after : β) where
  /-- The variables in scope at the place of use, as one type. `Unit` when there are none. -/
  γ : Type
  /-- The surrounding term, with a hole for a function of the scope. -/
  ctx : (γ → R.α) → β
  /-- The replaced expression, as a function of the scope. -/
  lhs : γ → R.α
  /-- Its replacement. -/
  rhs : γ → R.α
  /-- The rule permits the replacement at every value of the scope. -/
  ok : ∀ g, R.rel (lhs g) (rhs g)
  h_pre : before = ctx lhs
  h_post : after = ctx rhs

/-- A chain of steps from `a` to `b`: kernel-checked equalities and uses of approximation rules. -/
inductive Cert {β : Type} : β → β → Type 1 where
  /-- A proven equality. -/
  | exact {a b : β} (h : a = b) : Cert a b
  /-- One use of an approximation rule. `place` describes where, for the trust report. -/
  | approx {a b : β} (R : Rule) (place : String) (s : ApproxStep R a b) : Cert a b
  /-- Two chains joined end to end. -/
  | trans {a b c : β} : Cert a b → Cert b c → Cert a c

namespace Cert

variable {β : Type}

/-- The rule uses in the chain, in order, as (rule name, place) pairs. -/
def uses {a b : β} : Cert a b → List (String × String)
  | exact _ => []
  | approx R place _ => [(R.name, place)]
  | trans c d => c.uses ++ d.uses

/-- The chain uses only rules whose names are in `allowed`. -/
def UsesOnly {a b : β} (c : Cert a b) (allowed : List String) : Prop :=
  ∀ u ∈ c.uses, u.1 ∈ allowed

instance {a b : β} (c : Cert a b) (allowed : List String) : Decidable (c.UsesOnly allowed) :=
  inferInstanceAs (Decidable (∀ u ∈ c.uses, u.1 ∈ allowed))

/-- A chain that uses no approximation rule proves an equality. -/
theorem eq_of_uses_nil {a b : β} : (c : Cert a b) → c.uses = [] → a = b
  | exact h, _ => h
  | approx _ _ _, h => by simp [uses] at h
  | trans c d, h => by
    simp only [uses, List.append_eq_nil_iff] at h
    exact (eq_of_uses_nil c h.1).trans (eq_of_uses_nil d h.2)

/-- Carries a chain through a function `Φ`: a chain from `a` to `b` gives one from `Φ a` to `Φ b`.
Used when a stage changes the type, for example restricting the inputs to floats. -/
def map {β' : Type} (Φ : β → β') : {a b : β} → Cert a b → Cert (Φ a) (Φ b)
  | _, _, exact h => exact (congrArg Φ h)
  | _, _, approx R place s => approx R place
      { γ := s.γ, ctx := Φ ∘ s.ctx, lhs := s.lhs, rhs := s.rhs, ok := s.ok
        h_pre := congrArg Φ s.h_pre
        h_post := congrArg Φ s.h_post }
  | _, _, trans c d => trans (c.map Φ) (d.map Φ)

/-- Mapping a chain keeps its rule uses. -/
theorem uses_map {β' : Type} (Φ : β → β') {a b : β} (c : Cert a b) : (c.map Φ).uses = c.uses := by
  induction c with
  | exact => rfl
  | approx => rfl
  | trans c d ihc ihd => simp [map, uses, ihc, ihd]

/-- The trust report's rule section: each rule used, how many times, and the places. -/
def report {a b : β} (c : Cert a b) : String :=
  let names := c.uses.map Prod.fst |>.dedup
  if names.isEmpty then "No approximations: the chain is a proven equality." else
  String.intercalate "\n" <| names.map fun n =>
    let places := c.uses.filter (·.1 == n) |>.map Prod.snd
    s!"{n}: {places.length} use(s): " ++ String.intercalate "; " places

end Cert

/-- Rounding to the format `Flt e m`: replacing a real `a` by `a` rounded to that format. -/
noncomputable def Rule.round (name : String) (e m : ℕ) : Rule where
  name := name
  α := ℝ
  rel a b := b = Flt.rnd e m a

/-- The approximation `Round64`: rounding a real to the nearest Float64 leaves it unchanged. -/
noncomputable def Round64 : Rule := Rule.round "Round64" 11 52

/-- The approximation `Round32`: rounding a real to the nearest Float32 leaves it unchanged. -/
noncomputable def Round32 : Rule := Rule.round "Round32" 8 23

end Plato
