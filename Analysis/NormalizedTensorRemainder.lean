module

public import RawNormalizedTensorFamily
public import StripLocalization

/-!
# Actual smooth h remainder in the normalized transformed tensor

The global family is constructed by a real smooth height cutoff and the
actual fundamental-theorem quotient. Its equality with the source tensor
is proved at every noncritical point in the retained height interval.
Symmetry is proved from the actual nonlinear derivative, not assumed.
-/

@[expose] public section

set_option synthInstance.maxHeartbeats 200000

namespace WeightedCalderon.Profile

open Set
open scoped InnerProductSpace ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem congruence_fluxDerivative_symmetric (p β : ℝ) (A : E →L[ℝ] E) (Q u v : E) :
    ⟪u, (β • A.comp ((fluxDerivative p 1 Q).comp A.adjoint)) v⟫_ℝ =
      ⟪v, (β • A.comp ((fluxDerivative p 1 Q).comp A.adjoint)) u⟫_ℝ := by
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, inner_smul_right]
  rw [← A.adjoint_inner_left, ← A.adjoint_inner_left]
  exact congrArg (fun r : ℝ => β * r) (fluxDerivative_symmetric p 1 Q (A.adjoint u) (A.adjoint v))

theorem leadingNormalizedTensor_symmetric (n : ℕ) (p : ℝ) (hp : 1 < p) (s : ℝ)
    (u v : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪u, leadingNormalizedTensor n p hp s v⟫_ℝ = ⟪v, leadingNormalizedTensor n p hp s u⟫_ℝ := by
  unfold leadingNormalizedTensor
  exact congruence_fluxDerivative_symmetric p _ _ _ u v

def actualNormalizedTensorFamily (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (M : ℕ)
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  let A := correctedJacobianFamily n p hp ell theta z
  let Q := normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M) z
  (phaseRadius p hp z.1.2 ^ (2 - p) / (kappa p * A.det)) •
    A.comp ((fluxDerivative p 1 Q).comp A.adjoint)

theorem actualNormalizedTensorFamily_symmetric (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (M : ℕ)
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) (u w : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪u, actualNormalizedTensorFamily n p hp ell theta v M z w⟫_ℝ =
      ⟪w, actualNormalizedTensorFamily n p hp ell theta v M z u⟫_ℝ := by
  unfold actualNormalizedTensorFamily
  exact congruence_fluxDerivative_symmetric p _ _ _ u w

theorem exists_normalizedTensor_remainder (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ) :
    ∃ (H : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ →
        EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))) (δ : ℝ),
      0 < δ ∧ δ < C.radius ∧ ContDiff ℝ ∞ H ∧ IsFastPeriodicFamily (profilePeriod p) H ∧
      (∀ x : EuclideanSpace ℝ (Fin (n + 2)), ∀ s h : ℝ, |h| ≤ δ →
        profileCutoffRadius p < ‖normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M) ((x, s), h)‖ →
        actualNormalizedTensorFamily n p hp ell theta v M ((x, s), h) =
          leadingNormalizedTensor n p hp s + h • H ((x, s), h)) ∧
      (∀ x : EuclideanSpace ℝ (Fin (n + 2)), ∀ s h : ℝ, h ≠ 0 → |h| ≤ δ →
        profileCutoffRadius p < ‖normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M) ((x, s), h)‖ →
        ∀ u w : EuclideanSpace ℝ (Fin (n + 2)),
          ⟪u, H ((x, s), h) w⟫_ℝ = ⟪w, H ((x, s), h) u⟫_ℝ) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro he
    have hi := congrArg Fin.val he
    norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hi
  obtain ⟨Jreg, hJreg, hagree, hvalue, hprofile⟩ := exists_smooth_profileFlux_regularization p hp (0 : Fin (n + 2)) 1 h01
  let δ : ℝ := min 1 (C.radius / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos C.radius_pos)
  have hδR : δ < C.radius := (min_le_right _ _).trans_lt (half_lt_self C.radius_pos)
  let F := rawNormalizedTensorFamily n p hp ell theta v M Jreg
  have hF : ContDiffOn ℝ ∞ F {z | |z.2| < C.radius} :=
    rawNormalizedTensorFamily_contDiffOn n p hp ell theta C v hv M Jreg hJreg
  have hFp : IsFastPeriodicFamily (profilePeriod p) F := rawNormalizedTensorFamily_periodic n p hp ell theta v hvp M Jreg
  obtain ⟨G, hG, hGp, hGF⟩ := exists_smooth_strip_localization C.radius δ (profilePeriod p) hδR F hF hFp
  let H := Approximation.smoothDivide G
  have hH : ContDiff ℝ ∞ H := Approximation.smoothDivide_contDiff G hG
  have hHp : IsFastPeriodicFamily (profilePeriod p) H := smoothDivide_fastPeriodic G hG _ hGp
  have hG0 (x : EuclideanSpace ℝ (Fin (n + 2))) (s : ℝ) :
      G ((x, s), 0) = leadingNormalizedTensor n p hp s := by
    rw [hGF x s 0 (by simpa only [abs_zero] using hδ.le)]
    exact rawNormalizedTensorFamily_zero n p hp ell theta v M Jreg hprofile x s
  have hidentity (x : EuclideanSpace ℝ (Fin (n + 2))) (s h : ℝ) (hhδ : |h| ≤ δ)
      (hn : profileCutoffRadius p < ‖normalizedGradientFamily 0 1 ell theta (finiteProfileFamily p hp v M) ((x, s), h)‖) :
      actualNormalizedTensorFamily n p hp ell theta v M ((x, s), h) =
        leadingNormalizedTensor n p hp s + h • H ((x, s), h) := by
    have hfactor := Approximation.smoothDivide_factor G hG (x, s) h
    rw [hG0 x s, hGF x s h hhδ] at hfactor
    have hActual : F ((x, s), h) = actualNormalizedTensorFamily n p hp ell theta v M ((x, s), h) := by
      dsimp only [F, rawNormalizedTensorFamily, actualNormalizedTensorFamily]
      rw [regularization_fderiv_agrees_exterior p (profileCutoffRadius p) (profileCutoffRadius_pos p) Jreg hagree _ hn]
    rw [hActual] at hfactor
    exact (sub_eq_iff_eq_add.mp hfactor).trans (add_comm _ _)
  refine ⟨H, δ, hδ, hδR, hH, hHp, hidentity, ?_⟩
  intro x s h hh hhδ hn u w
  have hs := actualNormalizedTensorFamily_symmetric n p hp ell theta v M ((x, s), h) u w
  rw [hidentity x s h hhδ hn] at hs
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right] at hs
  have hk := leadingNormalizedTensor_symmetric n p hp s u w
  exact mul_left_cancel₀ hh (by linarith)

end

end WeightedCalderon.Profile
