module

public import NativeDensityNormalization
public import NativeLocalMatrixOperatorCLM
public import Proof.CalderonN.GreenWeak
public import Proof.CalderonN.MetricCalculus
public import Proof.CalderonN.MetricDivergence

/-! Literal metric negative-Laplacian on the REAL native LF test space and
actual metric-density-to-Euclidean matrix transport. All coefficient smoothness,
symmetry, positivity, reciprocal density, LF continuity and operator identities
come from the actual smooth SPD metric. The density/sign are retained exactly.
No metric/matrix operator identity or native regularity certificate is supplied.
AI-author Codex AI; pinned CalderonN metric divergence calculus
and Mathlib native test/distribution CLMs retain attribution and licenses. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open CalderonN CalderonN.Elliptic CalderonN.Elliptic.CutoffCommutator
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem metricDensity_nonzero (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) : ∀ x ∈ (S : Set E), chartVolume g x ≠ 0 := by
  intro x hx
  exact (Real.sqrt_pos.mpr (hg.2 x hx).det_pos).ne'

def nativeMetricNegativeTestCLM
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) : 𝓓(S,ℝ) →L[ℝ] 𝓓(S,ℝ) :=
  (localNativeTestMultiplier hn S (fun x => (chartVolume g x)⁻¹)
    ((contDiffOn_metric_volume hg).inv (metricDensity_nonzero S g hg))).comp
    (nativeLocalMatrixOperatorCLM hn S (fun i j x => divergenceCoeff g x i j)
      (contDiffOn_divergenceCoeff hg))

theorem nativeMetricNegativeTestCLM_apply
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (φ : 𝓓(S,ℝ)) (x : E) :
    nativeMetricNegativeTestCLM hn S g hg φ x = -laplace g φ x := by
  change (nativeLocalMatrixOperatorCLM hn S
    (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hg) φ x) *
      (chartVolume g x)⁻¹ = -laplace g φ x
  rw [nativeLocalMatrixOperatorCLM_apply]
  by_cases hx : x ∈ (S : Set E)
  · have hd := chartVolume_mul_laplace_eq_divergence S.isOpen hg
      φ.contDiff.contDiffOn hx
    change chartVolume g x*laplace g φ x =
      Lop (fun i j y => divergenceCoeff g y i j) φ x at hd
    rw [← hd]
    field_simp [metricDensity_nonzero S g hg x hx]
  · have hnot : x ∉ tsupport (φ : E → ℝ) := fun h => hx (φ.tsupport_subset h)
    have hz : laplace g φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hnot (tsupport_laplace_subset g φ h))
    simp only [Lop_eq_zero_of_not_mem_tsupport _ hnot,hz,neg_zero,zero_mul]

theorem densityNormalized_metric_negative_action
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (T : 𝓓'(S,ℝ)) (φ : 𝓓(S,ℝ)) :
    densityNormalizeDistribution hn S (chartVolume g) (contDiffOn_metric_volume hg)
      (metricDensity_nonzero S g hg) T
      (localMatrixTestOperator S (fun i j x => divergenceCoeff g x i j)
        (contDiffOn_divergenceCoeff hg)
        (fun i j x hx => divergenceCoeff_symm hg hx i j) φ) =
      T (nativeMetricNegativeTestCLM hn S g hg φ) := by
  rw [← nativeLocalMatrixOperatorCLM_eq_test hn S
    (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hg)
    (fun i j x hx => divergenceCoeff_symm hg hx i j) φ]
  rfl

theorem densityNormalized_metric_harmonic
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (T : 𝓓'(S,ℝ))
    (hT : ∀ φ : 𝓓(S,ℝ), T (nativeMetricNegativeTestCLM hn S g hg φ) = 0) :
    ∀ φ : 𝓓(S,ℝ),
      densityNormalizeDistribution hn S (chartVolume g) (contDiffOn_metric_volume hg)
        (metricDensity_nonzero S g hg) T
        (localMatrixTestOperator S (fun i j x => divergenceCoeff g x i j)
          (contDiffOn_divergenceCoeff hg)
          (fun i j x hx => divergenceCoeff_symm hg hx i j) φ) = 0 := by
  intro φ
  rw [densityNormalized_metric_negative_action]
  exact hT φ

end WeightedCalderon.DistributionRegularity
end
