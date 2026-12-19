module
public import MatrixPointMetricDensity
import Mathlib.Tactic

/-! Actual integrability and the converse metric-volume to Lebesgue matrix
point law. The physical rough forcing is rho times the metric forcing.
These identities keep the point mass separate and prove the required total
Lebesgue test integrals, rather than inferring them from a total integral equation.
New assembly: Codex AI; Mathlib Apache-2.0 and reviewed
metric density/local integration are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory CalderonN
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => X (m+1)

theorem integrable_matrix_test_of_metric_laplace
    (U : Set E) (hU : IsOpen U) (g : MetricField (m+1)) (hg : SmoothMetric U g)
    (f phi : E → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hs : tsupport phi ⊆ U)
    (hInt : Integrable (fun x => f x * (-laplace g phi x)) (chartVolumeMeasure U g)) :
    Integrable (fun x => f x * scalarMatrixNegativeDivergence
      (fun i j y => divergenceCoeff g y i j) phi x) := by
  have hden := (continuousOn_metricVolumeDensity hg).aemeasurable
    hU.measurableSet (μ := (volume : Measure E))
  have hWeighted : Integrable
      (fun x => chartVolume g x * (f x * (-laplace g phi x))) (volume.restrict U) := by
    have hi := (integrable_withDensity_iff_integrable_smul₀' hden.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hInt
    simpa only [chartVolume,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul]
      using! hi
  have hOn : IntegrableOn (fun x => f x * scalarMatrixNegativeDivergence
      (fun i j y => divergenceCoeff g y i j) phi x) U := by
    apply hWeighted.congr
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [scalarMatrixNegativeDivergence_divergenceCoeff U hU g hg phi
      hphi.contDiffOn x hx]
    ring
  exact hOn.integrable_of_forall_notMem_eq_zero (fun x hx => by
    rw [scalarMatrixNegativeDivergence_zero_off_tsupport _ phi x
      (fun h => hx (hs h)),mul_zero])

theorem metric_point_law_to_matrix
    (U : Set E) (hU : IsOpen U) (g : MetricField (m+1)) (hg : SmoothMetric U g)
    (q : E) (f Q : E → ℝ)
    (hf : LocallyIntegrableOn f U) (hQ : LocallyIntegrableOn Q U)
    (hPoint : ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ U →
      (∫ x,f x * (-laplace g phi x) ∂chartVolumeMeasure U g) =
      phi q + ∫ x,Q x * phi x ∂chartVolumeMeasure U g) :
    LocallyIntegrableOn (fun x => chartVolume g x * Q x) U ∧
      ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
        tsupport phi ⊆ U →
        Integrable (fun x => f x * scalarMatrixNegativeDivergence
          (fun i j y => divergenceCoeff g y i j) phi x) ∧
        Integrable (fun x => chartVolume g x * Q x * phi x) ∧
        (∫ x,f x * scalarMatrixNegativeDivergence
          (fun i j y => divergenceCoeff g y i j) phi x) =
          phi q + ∫ x,chartVolume g x * Q x * phi x := by
  have hF : LocallyIntegrableOn (fun x => chartVolume g x * Q x) U :=
    hQ.continuousOn_mul (continuousOn_metricVolumeDensity hg) hU.isLocallyClosed
  refine ⟨hF,?_⟩
  intro phi hphi hc hs
  have hMetricInt := integrable_scalar_metric_laplace_test
    U hU g hg f phi hf hphi hc hs
  have hFInt : Integrable (fun x => chartVolume g x * Q x * phi x) := by
    have hK := (hF.integrableOn_compact_subset hs hc).mul_continuousOn
      hphi.continuous.continuousOn hc
    exact hK.integrable_of_forall_notMem_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,mul_zero])
  refine ⟨integrable_matrix_test_of_metric_laplace
    U hU g hg f phi hphi hs hMetricInt,hFInt,?_⟩
  rw [integral_scalarMatrixNegativeDivergence_metricVolume U hU g hg f phi hphi hs,
    hPoint phi hphi hc hs,integral_chartVolume hU g hg]
  congr 1
  have hOutside : (∫ x in U,chartVolume g x * Q x * phi x) =
      ∫ x,chartVolume g x * Q x * phi x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),mul_zero]
  rw [← hOutside]
  apply integral_congr_ae
  filter_upwards with x
  change Q x * phi x * chartVolume g x = chartVolume g x * Q x * phi x
  ring

end WeightedCalderon.DistributionRegularity
