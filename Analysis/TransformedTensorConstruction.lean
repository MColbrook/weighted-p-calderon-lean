module

public import NormalizedTensorRemainder
public import LeadingTransformedTensor
public import PulledGradientControl
public import PeriodicCLMFamilyBounds
public import ApproximateTransformedGradient

/-!
# Actual transformed coefficient: diagonal model plus a symmetric h remainder

The compact-target noncriticality, actual nonlinear derivative, exact
leading diagonal tensor, true h quotient and all-order matrix-entry bounds
are combined here. No coefficient or solvability bridge is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped InnerProductSpace ContDiff

noncomputable section

def pulledTensorRemainder (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (H : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ →
      EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) (y : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  H ((correctedFlattenInverse n p hp ell theta C h hh hsmall y, flattenInverse p (y 1 / h)), h)

theorem actual_transformedFlux_fderiv_eq_normalizedTensor (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (γ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) (y : EuclideanSpace ℝ (Fin (n + 2)))
    (hQ : normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
      ((correctedFlattenInverse n p hp ell theta C h hh hsmall y, flattenInverse p (y 1 / h)), h) ≠ 0) :
    let x := correctedFlattenInverse n p hp ell theta C h hh hsmall y
    let J := fderiv ℝ (correctedFlatten n p hp h ell theta) x
    fderiv ℝ (transformedFlux p (γ x) J.det J)
      (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall) y) =
      (kappa p * γ x) • actualNormalizedTensorFamily n p hp ell theta v M
        ((x, flattenInverse p (y 1 / h)), h) := by
  dsimp only
  rw [actual_transformedFlux_fderiv_at_approximation n p hp ell theta C v hv M h hh hsmall γ y hQ]
  unfold actualNormalizedTensorFamily
  rw [← pulledJacobian_eq_family n p hp ell theta C h hh hsmall y]
  have hκ : kappa p ≠ 0 := (kappa_pos p hp).ne'
  have hj : (fderiv ℝ (correctedFlatten n p hp h ell theta)
      (correctedFlattenInverse n p hp ell theta C h hh hsmall y)).det ≠ 0 :=
    (correctedFlatten_det_pos n p hp ell theta C h hh hsmall _).ne'
  rw [smul_smul]
  congr 1
  field_simp [hκ, hj]
  <;> ring

theorem exists_actual_transformedTensor_remainder (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (γ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ (H : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ →
        EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))) (ε : ℝ),
      0 < ε ∧ ε < C.radius ∧ ContDiff ℝ ∞ H ∧ IsFastPeriodicFamily (profilePeriod p) H ∧
      (∀ h : ℝ, ∀ hh : 0 < h, h < ε → ∀ hsmall : |h| < C.radius, ∀ y ∈ K,
        ∀ u w : EuclideanSpace ℝ (Fin (n + 2)),
          ⟪u, pulledTensorRemainder n p hp ell theta C H h hh.ne' hsmall y w⟫_ℝ =
            ⟪w, pulledTensorRemainder n p hp ell theta C H h hh.ne' hsmall y u⟫_ℝ) ∧
      (∀ h : ℝ, ∀ hh : 0 < h, h < ε → ∀ hsmall : |h| < C.radius, ∀ y ∈ K,
        let x := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y
        let J := fderiv ℝ (correctedFlatten n p hp h ell theta) x
        ∀ u : EuclideanSpace ℝ (Fin (n + 2)),
          fderiv ℝ (transformedFlux p (γ x) J.det J)
            (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall) y) u =
            (kappa p * γ x) • (leadingModelAction n p hp (flattenInverse p (y 1 / h)) u +
              h • pulledTensorRemainder n p hp ell theta C H h hh.ne' hsmall y u)) ∧
      (∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, ∀ hh : 0 < h, h < ε → ∀ hsmall : |h| < C.radius,
        ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin (n + 2), ∀ i j : Fin (n + 2), ∀ y ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (fun z => pulledTensorRemainder n p hp ell theta C H h hh.ne' hsmall z
              (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i) y| ≤ B) := by
  obtain ⟨H, δ, hδ, hδR, hH, hHp, hidentity, hsym⟩ :=
    exists_normalizedTensor_remainder n p hp ell theta C v hv hvp M
  obtain ⟨η, hη, hηR, hnonzero⟩ :=
    pulled_normalizedGradient_uniform_nonvanishing n p hp ell theta C v hv hvp M K hK
  obtain ⟨ζ, hζ, hζR, hbounds⟩ :=
    pulled_endomorphism_uniform_scaled_bounds n p hp ell theta C H hH hHp K hK
  let ε : ℝ := min δ (min η ζ)
  have hε : 0 < ε := lt_min hδ (lt_min hη hζ)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hεζ : ε ≤ ζ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨H, ε, hε, hεδ.trans_lt hδR, hH, hHp, ?_, ?_, ?_⟩
  · intro h hh hs hsmall y hy u w
    have hn := hnonzero h hh (lt_of_lt_of_le hs hεη) hsmall y hy
    apply hsym _ _ h hh.ne' (by rw [abs_of_pos hh]; exact (lt_of_lt_of_le hs hεδ).le) hn u w
  · intro h hh hs hsmall y hy
    dsimp only
    intro u
    have hn := hnonzero h hh (lt_of_lt_of_le hs hεη) hsmall y hy
    have hQ : normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M)
        ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y, flattenInverse p (y 1 / h)), h) ≠ 0 :=
      norm_ne_zero_iff.mp (ne_of_gt (lt_trans (profileCutoffRadius_pos p) hn))
    rw [actual_transformedFlux_fderiv_eq_normalizedTensor n p hp ell theta C v hv M h hh.ne' hsmall γ y hQ]
    rw [hidentity _ _ h (by rw [abs_of_pos hh]; exact (lt_of_lt_of_le hs hεδ).le) hn]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      leadingNormalizedTensor_eq_model, pulledTensorRemainder]
  · intro r
    obtain ⟨B, hB, hbound⟩ := hbounds r
    refine ⟨B, hB, fun h hh hs hsmall k hk is i j y hy => ?_⟩
    exact hbound h hh (lt_of_lt_of_le hs hεζ).le hsmall k hk is i j y hy

end

end WeightedCalderon.Profile
