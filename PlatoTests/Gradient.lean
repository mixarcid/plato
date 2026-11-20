import Plato.Gradient

/-! Tests for `Plato.Gradient`: the pair-sum gradient on a concrete potential. -/

open Gradient

/-- Minus the gradient of a sum of squared distances. -/
example (pos : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    -(∇ (fun x => (fun p : Fin 2 → EuclideanSpace ℝ (Fin 3) => ∑ i, ∑ j with i < j, (fun r : ℝ => r) (‖p i - p j‖ ^ 2))
        (Function.invFun (fun (p : Fin 2 → EuclideanSpace ℝ (Fin 3)) =>
          (WithLp.toLp 2 fun i => p i.divNat i.modNat : EuclideanSpace ℝ (Fin (2 * 3)))) x))
      (WithLp.toLp 2 fun i => pos i.divNat i.modNat)) =
    WithLp.toLp 2 fun k => (∑ i, ∑ j with i < j,
      (Pi.single i ((-2 * (1 : ℝ)) • (pos i - pos j)) - Pi.single j ((-2 * (1 : ℝ)) • (pos i - pos j)) :
        Fin 2 → EuclideanSpace ℝ (Fin 3))) k.divNat k.modNat :=
  Plato.neg_grad_pair_sum (fun _ _ r => r) (fun _ _ => 1) pos fun _ _ _ => hasDerivAt_id _

#print axioms Plato.neg_grad_pair_sum
