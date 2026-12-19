module

public import AmplitudeRepresentativePairing
public import RescaledSobolevLift
public import SobolevWeakDivergence

/-!
# Exact physical compact-test pairing of a rescaled Sobolev graph

The actual graph base row is the true a.e. scalar dilation. Haar change of
variables yields precisely h^n in the source test pairing, without a
smooth representative or an h-dependent unspecified constant.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff Distributions

variable {n k : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

theorem base_inverseDilation_ae (h : ℝ) (hh : h ≠ 0) (U : WholeHk n k) :
    baseRepresentative (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh) U) =ᵐ[volume]
      amplitudeRescale h (baseRepresentative U) := by
  simpa only [SobolevSpace.domainMeasure, Measure.restrict_univ, amplitudeRescale] using!
    dilationWkpCLM_base_ae (by norm_num : (2 : ENNReal) ≠ (⊤ : ENNReal)) h⁻¹ (inv_ne_zero hh) U

theorem functionPairing_inverseDilation (h : ℝ) (hh : 0 < h) (U : WholeHk n k) (φ : SmoothTest Ω) :
    functionPairing (baseRepresentative
      (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U)) φ =
      h ^ n * functionPairing (baseRepresentative U) (fluxRescaledTest h hh.ne' φ) := by
  let I : Space n → ℝ := fun y => amplitudeRescale h (baseRepresentative U) y * φ y
  have hI : functionPairing (baseRepresentative
      (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U)) φ = ∫ y : Space n, I y := by
    apply integral_congr_ae
    filter_upwards [base_inverseDilation_ae h hh.ne' U] with y hy
    change baseRepresentative (dilationWkpCLM (by norm_num) h⁻¹ (inv_ne_zero hh.ne') U) y * φ y = I y
    rw [hy]
  have heq : (fun Y : Space n => baseRepresentative U Y * fluxRescaledTest h hh.ne' φ Y) =
      fun Y => I (h • Y) := by
    funext Y
    simp only [I, amplitudeRescale, fluxRescaledTest_apply, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  have hc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n)) I h (hR := hh.le)
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hc
  rw [hI]
  unfold functionPairing
  rw [heq, hc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hh.ne'), one_mul]


end WeightedCalderon.Nonlinear
