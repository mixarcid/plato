import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Matrix.Basic

/-! The molecular dynamics example: Lennard-Jones energy and Newtonian trajectories, written as simply as possible. -/

open Gradient
open NNReal

notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

noncomputable def lj_pair_U (σ : ℝ) (ε : ℝ) (p1: ℝ^3) (p2: ℝ^3) : ℝ :=
  let r := ‖p1 - p2‖
  4 * ε * ((σ/r)^12 - (σ/r)^6)


abbrev Positions (N : ℕ) := Fin N → ℝ^3
abbrev Velocities (N : ℕ) := Fin N → ℝ^3

variable {N: ℕ}

noncomputable def lj_U  (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos: Positions N) : ℝ :=
    ∑ i, ∑ j with i < j, lj_pair_U (σ i j) (ε i j) (pos i) (pos j)

def flatten_pos (pos : Positions N) : ℝ^(N*3) :=
  WithLp.toLp 2 fun i => pos i.divNat i.modNat

noncomputable def unflatten_pos : (ℝ^(N*3)) → (Fin N → ℝ^3) :=
  Function.invFun flatten_pos

noncomputable def flatten_U (U: Positions N → ℝ) : (ℝ^(N*3)) → ℝ :=
  fun x => U (unflatten_pos x)

/-- The force on each particle: minus the gradient of the energy, through the same flattening as `NewtonForward`. -/
noncomputable def lj_F (σ ε : Matrix (Fin N) (Fin N) ℝ) (pos : Positions N) : Positions N :=
  unflatten_pos (-(∇ (flatten_U (lj_U σ ε)) (flatten_pos pos)))

def NewtonForward (U : (ℝ^(N*3)) → ℝ) (initPos initVeloc : ℝ^(N*3)) : Type :=
  { x : ℝ → ℝ^(N*3) //
    x 0 = initPos ∧
    deriv x 0 = initVeloc ∧
    (∀ t ≥ 0, deriv (deriv x) t = -(∇ U (x t)) - (deriv x t)) ∧
    ContDiff ℝ 2 x
  }

noncomputable opaque newton_forward_flat (U : (ℝ^(N*3)) → ℝ) (initPos initVeloc : ℝ^(N*3))
    [Nonempty (NewtonForward U initPos initVeloc)] : NewtonForward U initPos initVeloc

noncomputable def newton_forward (U : Positions N → ℝ) (initPos initVeloc : Positions N)
  [Nonempty (NewtonForward (flatten_U U) (flatten_pos initPos) (flatten_pos initVeloc))] : ℝ → Positions N :=
  let x_flat := newton_forward_flat (flatten_U U) (flatten_pos initPos) (flatten_pos initVeloc)
  fun t => unflatten_pos (x_flat.val t)
