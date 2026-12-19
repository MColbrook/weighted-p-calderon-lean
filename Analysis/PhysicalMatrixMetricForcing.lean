module
public import SourcePhysicalLayerTrials
public import SmoothMatrixBoundaryLoad
public import ConductivityMetricSmooth

/-! Literal canonical physical matrix forcing versus the CONSTRUCTED true
conductivity metric. The negative divergence sign and density factor are
proved from the actual compact flux test, and the source compact closure
constructs one density cap before all layer trials/scales. The n>2 condition
is explicit; no metric/conductivity type-alias identification is assumed.
New Codex AI, reusing the attributed genuine forcing,
conductivity-metric algebra and Mathlib compactness calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem matrixBoundaryForcing_eq_negative_conductivityDivergence
    (A : CalderonN.MetricField n) (hA : CalderonN.SmoothMetric univ A)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) (x : Space n) :
    matrixBoundaryForcing A hA φ x = -conductivityDivergence A φ.toFun x := by
  rw [matrixBoundaryForcing_apply]
  rfl

theorem matrixBoundaryForcing_eq_metric_negative_laplace (hn : 2 < n)
    (A : CalderonN.MetricField n) (hA : CalderonN.SmoothMetric univ A)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) (x : Space n) :
    matrixBoundaryForcing A hA φ x = CalderonN.chartVolume (conductivityMetricField A) x *
      (-CalderonN.laplace (conductivityMetricField A) φ.toFun x) := by
  rw [matrixBoundaryForcing_eq_negative_conductivityDivergence,
    ← volume_mul_laplace_conductivity hn isOpen_univ A hA.1 hA.2 φ.toFun φ.contDiff.contDiffOn (mem_univ x)]
  ring

theorem exists_source_matrix_metric_density_bound
    (D : SmoothBoundedDomain n) (A : CalderonN.MetricField n)
    (hA : CalderonN.SmoothMetric univ A) :
    ∃ R : ℝ,0 ≤ R ∧ ∀ x∈(D.carrier : Set (Space n)),
      |CalderonN.chartVolume (conductivityMetricField A) x| ≤ R := by
  have hg := smoothMetric_conductivity A hA.1 hA.2
  have hρ : ContinuousOn (CalderonN.chartVolume (conductivityMetricField A))
      (closure (D.carrier : Set (Space n))) :=
    (CalderonN.contDiffOn_metric_volume hg).continuousOn.mono (subset_univ _)
  obtain ⟨R,hR⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn hρ
  refine ⟨max 0 R,le_max_left _ _,?_⟩
  intro x hx
  exact (show |CalderonN.chartVolume (conductivityMetricField A) x| ≤ R from
    (by simpa only [Real.norm_eq_abs] using hR x (subset_closure hx))).trans (le_max_right _ _)

end WeightedCalderon.GreenSource
