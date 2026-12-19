module
public import ScalarMatrixMetricVolume
import Mathlib.Tactic

/-! Exact conversion of a Lebesgue matrix point source to metric-volume
normalization. The rough source becomes R/rho, with rho the TRUE positive
metric density; neither a delta nor an arbitrary distribution is treated as L2.
New assembly: Codex AI. Attributed actual volume transport
and Mathlib Apache-2.0 local integration are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory CalderonN
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => X (m+1)

theorem locallyIntegrableOn_div_metricDensity
    (U : Set E) (hU : IsOpen U) (g : MetricField (m+1)) (hg : SmoothMetric U g)
    (F : E → ℝ) (hF : LocallyIntegrableOn F U) :
    LocallyIntegrableOn (fun x => F x / chartVolume g x) U := by
  have hρ : ContinuousOn (chartVolume g) U := continuousOn_metricVolumeDensity hg
  have hρ0 : ∀ x ∈ U,chartVolume g x ≠ 0 :=
    fun x hx => (Real.sqrt_pos.mpr (hg.2 x hx).det_pos).ne'
  simpa only [div_eq_mul_inv,Pi.inv_apply] using!
    hF.mul_continuousOn (hρ.inv₀ hρ0) hU.isLocallyClosed

theorem integral_div_metricDensity_compact_test
    (U : Set E) (hU : IsOpen U) (g : MetricField (m+1)) (hg : SmoothMetric U g)
    (F phi : E → ℝ) (hF : LocallyIntegrableOn F U)
    (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hs : tsupport phi ⊆ U) :
    Integrable (fun x => F x / chartVolume g x * phi x) (chartVolumeMeasure U g) ∧
      (∫ x,F x / chartVolume g x * phi x ∂chartVolumeMeasure U g) =
        ∫ x,F x * phi x := by
  have hFl := locallyIntegrableOn_div_metricDensity U hU g hg F hF
  refine ⟨WeightedCalderon.GreenSource.integrable_compactProduct_metricVolume
    hU hg hFl hphi.continuous hc hs,?_⟩
  rw [integral_chartVolume hU g hg]
  have heq : (∫ x in U,(F x / chartVolume g x * phi x) *
      Real.sqrt (g x).det) = ∫ x in U,F x * phi x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have hρ0 : chartVolume g x ≠ 0 :=
      (Real.sqrt_pos.mpr (hg.2 x hx).det_pos).ne'
    change F x / chartVolume g x * phi x * chartVolume g x = F x * phi x
    field_simp
  rw [heq]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),mul_zero]

theorem matrix_point_law_to_metric_volume
    (U : Set E) (hU : IsOpen U) (g : MetricField (m+1)) (hg : SmoothMetric U g)
    (q : E) (f F : E → ℝ)
    (hf : LocallyIntegrableOn f U) (hF : LocallyIntegrableOn F U)
    (hPoint : ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ U →
      (∫ x,f x * scalarMatrixNegativeDivergence
        (fun i j y => divergenceCoeff g y i j) phi x) =
      phi q + ∫ x,F x * phi x) :
    LocallyIntegrableOn (fun x => F x / chartVolume g x) U ∧
      ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
        tsupport phi ⊆ U →
        Integrable (fun x => f x * (-laplace g phi x)) (chartVolumeMeasure U g) ∧
        Integrable (fun x => F x / chartVolume g x * phi x)
          (chartVolumeMeasure U g) ∧
        (∫ x,f x * (-laplace g phi x) ∂chartVolumeMeasure U g) =
          phi q + ∫ x,F x / chartVolume g x * phi x
            ∂chartVolumeMeasure U g := by
  refine ⟨locallyIntegrableOn_div_metricDensity U hU g hg F hF,?_⟩
  intro phi hphi hc hs
  obtain ⟨hInt,hPair⟩ := integral_div_metricDensity_compact_test
    U hU g hg F phi hF hphi hc hs
  refine ⟨integrable_scalar_metric_laplace_test U hU g hg f phi hf hphi hc hs,
    hInt,?_⟩
  rw [hPair]
  exact (integral_scalarMatrixNegativeDivergence_metricVolume
    U hU g hg f phi hphi hs).symm.trans (hPoint phi hphi hc hs)

end WeightedCalderon.DistributionRegularity
