module

public import CoordinatePiola
public import WeakProblem
public import LeadingJacobian
public import TransformedGradient
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Genuine weak Piola pairing without differentiation of the flux

The Jacobian change-of-variables theorem and the actual gradient chain
rule prove the integral identity for any vector field.  Thus it remains
valid when a p-flux is only locally integrable at critical points. No
pointwise derivative of the flux is used.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem integral_Piola_pairing
    (e : Space n ≃ₜ Space n) (he : ContDiff ℝ ∞ (e : Space n → Space n))
    (hdet : ∀ x, 0 < (fderiv ℝ (e : Space n → Space n) x).det)
    (Z : Space n → Space n) (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ y : Space n, ⟪diffeomorphFluxPushforward e Z y, gradient φ y⟫_ℝ) =
      ∫ x : Space n, ⟪Z x, gradient (fun y => φ (e y)) x⟫_ℝ := by
  have hchange : (∫ y : Space n, ⟪diffeomorphFluxPushforward e Z y, gradient φ y⟫_ℝ) =
      ∫ x : Space n, |(fderiv ℝ (e : Space n → Space n) x).det| *
        ⟪diffeomorphFluxPushforward e Z (e x), gradient φ (e x)⟫_ℝ := by
    simpa using MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul
      (μ := (volume : Measure (Space n))) (f := e.toOpenPartialHomeomorph)
      (f' := fderiv ℝ (e : Space n → Space n))
      (fun x hx => (he.differentiable (by simp) x).hasFDerivAt)
      (fun y : Space n => ⟪diffeomorphFluxPushforward e Z y, gradient φ y⟫_ℝ)
  rw [hchange]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change |(fderiv ℝ (e : Space n → Space n) x).det| *
      ⟪diffeomorphFluxPushforward e Z (e x), gradient φ (e x)⟫_ℝ =
        ⟪Z x, gradient (fun y => φ (e y)) x⟫_ℝ
    rw [abs_of_pos (hdet x)]
    unfold diffeomorphFluxPushforward
    rw [e.symm_apply_apply, inner_smul_left,
      gradient_comp_fderiv_adjoint (e : Space n → Space n) φ x
        (he.differentiable (by simp) x) (hφ.differentiable (by simp) (e x))]
    have hinner : ⟪Z x, (fderiv ℝ (e : Space n → Space n) x).adjoint (gradient φ (e x))⟫_ℝ =
        ⟪fderiv ℝ (e : Space n → Space n) x (Z x), gradient φ (e x)⟫_ℝ := by
      rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rw [hinner]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [(hdet x).ne']

theorem corrected_integral_Piola_pairing (m : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : Space (m + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (Z : Space (m + 2) → Space (m + 2))
    (φ : Space (m + 2) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ y : Space (m + 2),
      ⟪diffeomorphFluxPushforward (correctedFlattenHomeomorph m p hp ell theta C h hh hsmall) Z y,
        gradient φ y⟫_ℝ) =
      ∫ x : Space (m + 2), ⟪Z x, gradient (fun y => φ (correctedFlatten m p hp h ell theta y)) x⟫_ℝ :=
  integral_Piola_pairing (correctedFlattenHomeomorph m p hp ell theta C h hh hsmall)
    (correctedFlatten_contDiff m p hp h ell theta C.ell_smooth C.theta_smooth)
    (correctedFlatten_det_pos m p hp ell theta C h hh hsmall) Z φ hφ

end

end WeightedCalderon.Profile
