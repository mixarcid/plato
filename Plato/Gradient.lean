import Mathlib

/-!
Gradients of pair sums. `neg_grad_pair_sum` computes minus the gradient of
`∑ i, ∑ j with i < j, φ i j (‖p i - p j‖ ^ 2)` with respect to the flattened points, as a sum of
equal and opposite contributions to points `i` and `j`. Points are flattened as
`fun k => p k.divNat k.modNat`, point `i`'s component `c` at `finProdFinEquiv (i, c)`.
-/

open Gradient

namespace Plato
variable {N d : ℕ}

/-- The point of flat coordinate `finProdFinEquiv (i, c)` is `i`. -/
theorem fpe_divNat (i : Fin N) (c : Fin d) : (finProdFinEquiv (i, c)).divNat = i := by
  have := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, c))
  rwa [finProdFinEquiv_symm_apply] at this

/-- The component of flat coordinate `finProdFinEquiv (i, c)` is `c`. -/
theorem fpe_modNat (i : Fin N) (c : Fin d) : (finProdFinEquiv (i, c)).modNat = c := by
  have := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, c))
  rwa [finProdFinEquiv_symm_apply] at this

/-- A flat coordinate is rebuilt from its point and component. -/
theorem fpe_divNat_modNat (k : Fin (N * d)) : finProdFinEquiv (k.divNat, k.modNat) = k := by
  rw [← finProdFinEquiv_symm_apply, Equiv.apply_symm_apply]

/-- Unflattening reads point `i`'s component `c` at `finProdFinEquiv (i, c)`. -/
theorem invFun_flatten (x : EuclideanSpace ℝ (Fin (N * d))) :
    Function.invFun (fun (p : Fin N → EuclideanSpace ℝ (Fin d)) => WithLp.toLp 2 fun i => p i.divNat i.modNat) x =
      fun i => WithLp.toLp 2 fun c => x (finProdFinEquiv (i, c)) := by
  have hinj : Function.Injective (fun (p : Fin N → EuclideanSpace ℝ (Fin d)) =>
      (WithLp.toLp 2 fun i => p i.divNat i.modNat : EuclideanSpace ℝ (Fin (N * d)))) := by
    intro p q h
    funext i; ext c
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (N * d)) => x (finProdFinEquiv (i, c))) h
    simpa [fpe_divNat, fpe_modNat] using this
  have hx : x = WithLp.toLp 2 fun k => (fun i => (WithLp.toLp 2 fun c => x (finProdFinEquiv (i, c)) :
      EuclideanSpace ℝ (Fin d))) k.divNat k.modNat := by
    ext k; simp [fpe_divNat_modNat]
  conv_lhs => rw [hx]
  exact Function.leftInverse_invFun hinj (fun i => WithLp.toLp 2 fun c => x (finProdFinEquiv (i, c)))

/-- A gradient component is the derivative applied to the basis vector. -/
theorem gradient_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    {D : StrongDual ℝ (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι} (h : HasFDerivAt f D x) (k : ι) :
    (∇ f x) k = D (EuclideanSpace.single k 1) := by
  rw [h.hasGradientAt.gradient]
  have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single k 1) (y := D)
  rw [real_inner_comm, EuclideanSpace.inner_single_left] at this
  simpa using this

/-- The derivative of the squared distance between points `i` and `j`, in flat coordinates. -/
theorem hasFDerivAt_dist_sq (x : EuclideanSpace ℝ (Fin (N * d))) (i j : Fin N) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (N * d)) =>
        ∑ c : Fin d, (x (finProdFinEquiv (i, c)) - x (finProdFinEquiv (j, c))) ^ 2)
      (∑ c : Fin d, (2 * (x (finProdFinEquiv (i, c)) - x (finProdFinEquiv (j, c)))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (i, c)) - EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (j, c)))) x := by
  apply HasFDerivAt.fun_sum
  intro c _
  have hi := (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (i, c))).hasFDerivAt (x := x)
  have hj := (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (j, c))).hasFDerivAt (x := x)
  have := (hi.sub hj).pow 2
  simpa using this

/-- The squared distance between points `i` and `j` of the unflattened `x`. -/
theorem norm_sq_unflatten (x : EuclideanSpace ℝ (Fin (N * d))) (i j : Fin N) :
    ‖(WithLp.toLp 2 fun c => x (finProdFinEquiv (i, c)) : EuclideanSpace ℝ (Fin d)) -
        WithLp.toLp 2 fun c => x (finProdFinEquiv (j, c))‖ ^ 2 =
      ∑ c : Fin d, (x (finProdFinEquiv (i, c)) - x (finProdFinEquiv (j, c))) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- Summing over point `i`'s components picks out the basis vector's component, if it is in point `i`. -/
theorem sum_mul_single_fpe (f : Fin d → ℝ) (i : Fin N) (k : Fin (N * d)) :
    ∑ c, f c * (EuclideanSpace.single k (1 : ℝ)) (finProdFinEquiv (i, c)) =
      if k.divNat = i then f k.modNat else 0 := by
  simp only [PiLp.single_apply]
  have : ∀ c, (finProdFinEquiv (i, c) = k) ↔ (c = k.modNat ∧ k.divNat = i) := by
    intro c
    constructor
    · rintro rfl; exact ⟨(fpe_modNat i c).symm, fpe_divNat i c⟩
    · rintro ⟨rfl, rfl⟩; exact fpe_divNat_modNat k
  simp only [this, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Minus the gradient of a pair sum `∑ i, ∑ j with i < j, φ i j (‖p i - p j‖ ^ 2)`, at flattened
points `pos`: each pair adds `c i j • (pos i - pos j)` to point `i` and subtracts it from point `j`.
Exact; needs `HasDerivAt (φ i j) (-c i j / 2)` at each pair's squared distance. -/
theorem neg_grad_pair_sum (φ : Fin N → Fin N → ℝ → ℝ) (c : Fin N → Fin N → ℝ)
    (pos : Fin N → EuclideanSpace ℝ (Fin d))
    (h : ∀ i j, i < j → HasDerivAt (φ i j) (-c i j / 2) (‖pos i - pos j‖ ^ 2)) :
    -(∇ (fun x => (fun p : Fin N → EuclideanSpace ℝ (Fin d) => ∑ i, ∑ j with i < j, φ i j (‖p i - p j‖ ^ 2))
        (Function.invFun (fun (p : Fin N → EuclideanSpace ℝ (Fin d)) =>
          (WithLp.toLp 2 fun i => p i.divNat i.modNat : EuclideanSpace ℝ (Fin (N * d)))) x))
      (WithLp.toLp 2 fun i => pos i.divNat i.modNat)) =
    WithLp.toLp 2 fun k => (∑ i, ∑ j with i < j,
      (Pi.single i (c i j • (pos i - pos j)) - Pi.single j (c i j • (pos i - pos j)) :
        Fin N → EuclideanSpace ℝ (Fin d))) k.divNat k.modNat := by
  set x : EuclideanSpace ℝ (Fin (N * d)) := WithLp.toLp 2 fun i => pos i.divNat i.modNat with hxdef
  have hx : ∀ i c, x (finProdFinEquiv (i, c)) = pos i c := by
    intro i c; simp [hxdef, fpe_divNat, fpe_modNat]
  simp only [invFun_flatten, norm_sq_unflatten]
  have hd : ∀ i j, ‖pos i - pos j‖ ^ 2 = ∑ c : Fin d, (x (finProdFinEquiv (i, c)) - x (finProdFinEquiv (j, c))) ^ 2 := by
    intro i j; rw [EuclideanSpace.norm_sq_eq]; simp [hx]
  have hterm : ∀ i j, i < j → HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (N * d)) =>
      φ i j (∑ c : Fin d, (x (finProdFinEquiv (i, c)) - x (finProdFinEquiv (j, c))) ^ 2))
      ((-c i j / 2) • ∑ c : Fin d, (2 * (x (finProdFinEquiv (i, c)) - x (finProdFinEquiv (j, c)))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (i, c)) -
          EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (j, c)))) x := by
    intro i j hij
    have h1 := h i j hij
    rw [hd] at h1
    exact h1.comp_hasFDerivAt x (hasFDerivAt_dist_sq x i j)
  have hD := HasFDerivAt.fun_sum (u := Finset.univ) (x := x) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ.filter (i < ·)) fun j hj =>
      hterm i j (Finset.mem_filter.mp hj).2
  ext k
  rw [PiLp.neg_apply, gradient_apply hD]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_sub, Pi.sub_apply, PiLp.proj_apply, hx, smul_eq_mul, WithLp.ofLp_sum, PiLp.sub_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_single_fpe, Pi.single_apply]
  by_cases hi : k.divNat = i <;> by_cases hjj : k.divNat = j
  · exact absurd (hi.symm.trans hjj) hij.ne
  · subst hi; simp [hjj]; ring
  · subst hjj; simp [hi]; ring
  · simp [hi, hjj]

/-- Unflattening a flattened family of points gives it back. -/
theorem unflatten_flatten (G : Fin N → EuclideanSpace ℝ (Fin d)) :
    Function.invFun (fun (p : Fin N → EuclideanSpace ℝ (Fin d)) =>
        (WithLp.toLp 2 fun i => p i.divNat i.modNat : EuclideanSpace ℝ (Fin (N * d))))
      (WithLp.toLp 2 fun k => G k.divNat k.modNat) = G := by
  rw [invFun_flatten]
  funext i; ext c
  simp [fpe_divNat, fpe_modNat]

/-- Flattening an unflattened vector gives it back. -/
theorem flatten_unflatten (x : EuclideanSpace ℝ (Fin (N * d))) :
    (WithLp.toLp 2 fun k => Function.invFun (fun (p : Fin N → EuclideanSpace ℝ (Fin d)) =>
        (WithLp.toLp 2 fun i => p i.divNat i.modNat : EuclideanSpace ℝ (Fin (N * d)))) x
      k.divNat k.modNat : EuclideanSpace ℝ (Fin (N * d))) = x := by
  rw [invFun_flatten]
  ext k
  simp [fpe_divNat_modNat]

end Plato
