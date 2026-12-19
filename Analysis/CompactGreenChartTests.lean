module

public import CompactGreenChartIntegrability
public import Proof.CalderonN.MetricCalculus

/-! Genuine compact chart tests and their actual local Laplacians.
The chart test is extended by zero with its true compact support; its smoothness
comes from the pinned OpenAICalderon chart-test theorem. The local Laplace
covariance is the separately reviewed actual-germ theorem. Global smoothness of
the test Laplacian is proved by its vanishing germ off the compact support,
without assuming the metric is regular outside the displayed open set.
Author of the new Euclidean assembly: Codex AI primary Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem smooth_compact_laplace_of_compact_test
    {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {φ : Y → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    ContDiff ℝ ∞ (CalderonN.laplace g φ) ∧
      HasCompactSupport (CalderonN.laplace g φ) ∧
      tsupport (CalderonN.laplace g φ) ⊆ tsupport φ := by
  have hs := CalderonN.tsupport_laplace_subset g φ
  refine ⟨?_,hφc.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (CalderonPatch.contDiffOn_coordinateLaplace hU hg hφ.contDiffOn).contDiffAt
      (hU.mem_nhds hx)
  · have hn : x ∉ tsupport φ := fun ht => hx (hφU ht)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport (fun ht => hy (hs ht))

theorem contDiff_chartTest_euclidean
    (e : OpenPartialHomeomorph Y Y) (he : ContDiffOn ℝ ∞ e e.source)
    {u : Y → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hus : tsupport u ⊆ e.target) :
    ContDiff ℝ ∞ (CalderonN.chartTest e u) := by
  exact (CalderonN.contMDiff_chartTest (J := 𝓘(ℝ,Y))
    e he.contMDiffOn hu huc hus).contDiff

theorem laplace_chartTest_in_smooth_chart
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric e.source g)
    {u : Y → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hus : tsupport u ⊆ e.target) {y : Y} (hy : y ∈ e.target) :
    CalderonN.laplace g (CalderonN.chartTest e u) (e.symm y) =
      CalderonN.laplace (CalderonN.pullbackMetric g e.symm) u y := by
  let v := CalderonN.chartTest e u
  have hv : ContDiff ℝ ∞ v := contDiff_chartTest_euclidean e he hu huc hus
  have hvu : EqOn (v ∘ e.symm) u e.target := by
    intro x hx
    simp only [v,CalderonN.chartTest,Function.comp_apply,
      indicator_of_mem (e.map_target hx),e.right_inv hx]
  have hJac := CalderonN.coordinateJacobian_det_ne_zero
    (fderiv_bijective_of_smooth_local_chart hes he hy)
  have hc := WeightedCalderon.ConductivityMetric.laplace_pullbackMetric_of_contDiffOn
    e.open_source e.open_target g hg e.symm hes
      (fun x hx => e.map_target hx) v hv.contDiffOn y hy hJac
  exact hc.symm.trans (CalderonN.laplace_congrOn e.open_target
    (fun _ _ => rfl) hvu hy)

theorem integrable_laplace_product_metricVolume
    {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {f φ : Y → ℝ} (hf : LocallyIntegrableOn f U)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x => f x * (-CalderonN.laplace g φ x))
      (CalderonN.chartVolumeMeasure U g) := by
  obtain ⟨hs,hc,ht⟩ := smooth_compact_laplace_of_compact_test hU hg hφ hφc hφU
  exact integrable_compactProduct_metricVolume hU hg hf hs.continuous.neg hc.neg
    (by
      have hNeg : Function.support (fun x => -CalderonN.laplace g φ x) ⊆
          Function.support (CalderonN.laplace g φ) := by
        intro x hx hz
        exact hx (by simpa only [hz,neg_zero])
      exact (closure_mono hNeg).trans (ht.trans hφU))

end WeightedCalderon.GreenSource
end
