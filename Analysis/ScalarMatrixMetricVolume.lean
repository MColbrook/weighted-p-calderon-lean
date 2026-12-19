module
public import ScalarMatrixMetricOperator
public import ScalarMatrixGermLocality
public import ConductivityMetricVolume
public import CompactGreenChartTests
import Mathlib.Tactic

/-! Exact Lebesgue matrix-test and genuine metric-volume transport, with
separate actual integrability under local L1. This retains the real density and
sign and does not infer integrability from a total integral identity.
New assembly: Codex AI; attributed metric-density and
compact-test formulas of the existing independent-reviewed chain are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem scalarMatrix_metricVolumeMeasure_eq
    (U : Set (X n)) (g : MetricField n) :
    WeightedCalderon.ConductivityMetric.metricVolumeMeasure U g =
      chartVolumeMeasure U g := by
  rfl

theorem integral_scalarMatrixNegativeDivergence_metricVolume
    (U : Set (X n)) (hU : IsOpen U) (g : MetricField n) (hg : SmoothMetric U g)
    (f phi : X n → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hsupp : tsupport phi ⊆ U) :
    (∫ x,f x * scalarMatrixNegativeDivergence
      (fun i j y => divergenceCoeff g y i j) phi x) =
      ∫ x,f x * (-laplace g phi x) ∂chartVolumeMeasure U g := by
  rw [← scalarMatrix_metricVolumeMeasure_eq U g,
    WeightedCalderon.ConductivityMetric.integral_metricVolume hU g hg]
  have hset : (∫ x in U,f x * scalarMatrixNegativeDivergence
      (fun i j y => divergenceCoeff g y i j) phi x) =
      ∫ x,f x * scalarMatrixNegativeDivergence
        (fun i j y => divergenceCoeff g y i j) phi x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hn : x ∉ tsupport phi := fun h => hx (hsupp h)
    rw [scalarMatrixNegativeDivergence_zero_off_tsupport _ phi x hn,mul_zero]
  rw [← hset]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  have h := scalarMatrixNegativeDivergence_divergenceCoeff U hU g hg phi hphi.contDiffOn x hx
  change f x * scalarMatrixNegativeDivergence
    (fun i j y => divergenceCoeff g y i j) phi x =
      chartVolume g x * (f x * (-laplace g phi x))
  rw [h]
  ring

theorem integrable_scalar_metric_laplace_test
    {m : ℕ} (U : Set (X (m+1))) (hU : IsOpen U)
    (g : MetricField (m+1)) (hg : SmoothMetric U g)
    (f phi : X (m+1) → ℝ) (hf : LocallyIntegrableOn f U)
    (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hsupp : tsupport phi ⊆ U) :
    Integrable (fun x => f x * (-laplace g phi x)) (chartVolumeMeasure U g) :=
  WeightedCalderon.GreenSource.integrable_laplace_product_metricVolume
    hU hg hf hphi hc hsupp

end WeightedCalderon.DistributionRegularity
