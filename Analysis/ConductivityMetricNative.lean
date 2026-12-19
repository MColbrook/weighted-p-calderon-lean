module

public import ConductivityMetricVolume
public import Proof.CalderonN.GreenRestriction
public import Proof.CalderonN.MetricPullback

/-!
# Native metric measure and the actual conductivity gauge law

The constructed measure is definitionally the existing native chart volume
measure. The native local-integrability theorem is reused with attribution.
The last theorem derives the literal conductivity pushforward law from an
actual metric pullback identity and an invertible actual coordinate Jacobian.
It is an algebraic implication, not existence of an isometry or elimination
of the unknown physical gauge. Author: Codex AI;
reuses the attributed OpenAICalderon chart-volume/pullback proofs and Mathlib.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set
open scoped ContDiff Matrix

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem metricVolumeMeasure_eq_native (Ω : Set (CalderonN.X n)) (g : CalderonN.MetricField n) :
    metricVolumeMeasure Ω g = CalderonN.chartVolumeMeasure Ω g := rfl

theorem locallyIntegrableOn_of_metricVolume_integrable {Ω : Set (CalderonN.X n)}
    (hΩ : IsOpen Ω) (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric Ω g)
    (f : CalderonN.X n → ℝ) (hf : Integrable f (metricVolumeMeasure Ω g)) :
    LocallyIntegrableOn f Ω :=
  CalderonN.locallyIntegrableOn_of_integrable_chartVolume hΩ hg hf

set_option maxHeartbeats 1500000 in
theorem conductivity_pushforward_of_metric_pullback (hn : 2 < n)
    (A₁ A₂ : CalderonN.MetricField n) (F : CalderonN.X n → CalderonN.X n)
    (x : CalderonN.X n) (hA₁ : (A₁ x).PosDef) (hA₂ : (A₂ (F x)).PosDef)
    (hJ : (CalderonN.coordinateJacobian F x).det ≠ 0)
    (hmetric : conductivityMetricField A₁ x =
      CalderonN.pullbackMetric (conductivityMetricField A₂) F x) :
    A₂ (F x) = |(CalderonN.coordinateJacobian F x).det|⁻¹ •
      (CalderonN.coordinateJacobian F x * A₁ x * (CalderonN.coordinateJacobian F x)ᵀ) := by
  haveI : NeZero n := ⟨by omega⟩
  let J := CalderonN.coordinateJacobian F x
  have hJunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hJTunit : IsUnit (Jᵀ).det := by rwa [Matrix.det_transpose]
  have hInv : J * (conductivityMetricField A₁ x)⁻¹ * Jᵀ =
      (conductivityMetricField A₂ (F x))⁻¹ := by
    rw [hmetric]
    change J * (Jᵀ * conductivityMetricField A₂ (F x) * J)⁻¹ * Jᵀ = _
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc
      _ = (J * J⁻¹) * (conductivityMetricField A₂ (F x))⁻¹ * ((Jᵀ)⁻¹ * Jᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv J hJunit, Matrix.nonsing_inv_mul (Jᵀ) hJTunit]; simp
  have hvol : CalderonN.chartVolume (conductivityMetricField A₁) x =
      |J.det| * CalderonN.chartVolume (conductivityMetricField A₂) (F x) := by
    calc
      _ = CalderonN.chartVolume (CalderonN.pullbackMetric (conductivityMetricField A₂) F) x :=
        congrArg (fun M : CalderonN.Mat n ↦ Real.sqrt M.det) hmetric
      _ = _ := CalderonN.chartVolume_pullbackMetric (conductivityMetricField A₂) F x
  have hrec₁ : CalderonN.chartVolume (conductivityMetricField A₁) x •
      (conductivityMetricField A₁ x)⁻¹ = A₁ x :=
    density_inverse_eq_conductivity hn (A₁ x) hA₁
  have hrec₂ : CalderonN.chartVolume (conductivityMetricField A₂) (F x) •
      (conductivityMetricField A₂ (F x))⁻¹ = A₂ (F x) :=
    density_inverse_eq_conductivity hn (A₂ (F x)) hA₂
  change A₂ (F x) = |J.det|⁻¹ • (J * A₁ x * Jᵀ)
  symm
  calc
    _ = |J.det|⁻¹ • (J *
        (CalderonN.chartVolume (conductivityMetricField A₁) x • (conductivityMetricField A₁ x)⁻¹) * Jᵀ) :=
      by rw [hrec₁]
    _ = (|J.det|⁻¹ * CalderonN.chartVolume (conductivityMetricField A₁) x) •
        (J * (conductivityMetricField A₁ x)⁻¹ * Jᵀ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = CalderonN.chartVolume (conductivityMetricField A₂) (F x) •
        (conductivityMetricField A₂ (F x))⁻¹ := by
      rw [hInv, hvol, inv_mul_cancel_left₀ (abs_ne_zero.mpr hJ)]
    _ = A₂ (F x) := hrec₂

end WeightedCalderon.ConductivityMetric
