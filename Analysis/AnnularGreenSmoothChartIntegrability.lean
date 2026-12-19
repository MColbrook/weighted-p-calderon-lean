module

public import AnnularGreenGerm
public import CompactGreenChartTests

/-! Actual compact-annulus integrability and support separation for smooth-chart transport of the weaker Green law. The kernel need only be smooth OFF the pole; the compact test Laplacian genuinely vanishes near that pole. No across-pole column integrability is assumed. Codex AI reuses root CompactGreenChartTests/Integrability with authorship disclosed and pinned Mathlib/CalderonN metric-volume calculus. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open Filter MeasureTheory Set TopologicalSpace CalderonN
open scoped ContDiff ENNReal Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem integrable_annular_laplace_product_metricVolume
    {U : Set Y} (hU : IsOpen U) {g : MetricField (m+1)} (hg : SmoothMetric U g)
    {G : Y × Y → ℝ} (hG : ContDiffOn ℝ ∞ G (OffDiagonal U))
    {q : Y} (hq : q ∈ U) {φ : Y → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hsep : q ∉ tsupport (laplace g φ)) :
    Integrable (fun x => G (x,q)*(-laplace g φ x)) (chartVolumeMeasure U g) := by
  obtain ⟨hLap,hLapc,hLapSupp⟩ :=
    smooth_compact_laplace_of_compact_test hU hg hφ hφc hφU
  let K := tsupport (laplace g φ)
  let ρ : Y → ℝ := fun x => Real.sqrt (g x).det
  have hKU : K ⊆ U := hLapSupp.trans hφU
  have hρ : ContinuousOn ρ U := continuousOn_metricVolumeDensity hg
  have hcol : ContinuousOn (fun x => G (x,q)) K :=
    (hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx => by
        refine ⟨hKU hx,hq,?_⟩
        intro he
        have he' : x = q := he
        exact hsep (he' ▸ hx))).continuousOn
  have hcont : ContinuousOn (fun x => G (x,q)*(-laplace g φ x)*ρ x) K :=
    (hcol.mul hLap.continuous.neg.continuousOn).mul (hρ.mono hKU)
  have hInt : Integrable (fun x => G (x,q)*(-laplace g φ x)*ρ x) :=
    (hcont.integrableOn_compact hLapc).integrable_of_forall_notMem_eq_zero
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx,neg_zero,mul_zero,zero_mul])
  have hWeighted : Integrable (fun x => ρ x*(G (x,q)*(-laplace g φ x)))
      (volume.restrict U) := hInt.integrableOn.congr (.of_forall fun x => by ring)
  have hden := hρ.aemeasurable hU.measurableSet (μ := (volume : Measure Y))
  unfold chartVolumeMeasure
  apply (integrable_withDensity_iff_integrable_smul₀' hden.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
  simpa only [ρ,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul] using hWeighted

theorem annular_laplace_chartTest_support_avoids
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {g : MetricField (m+1)} (hg : SmoothMetric e.source g)
    {u : Y → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hus : tsupport u ⊆ e.target) {y : Y} (hy : y ∈ e.target)
    (hsep : y ∉ tsupport (laplace (pullbackMetric g e.symm) u)) :
    e.symm y ∉ tsupport (laplace g (chartTest e u)) := by
  have hEq : laplace g (chartTest e u) =ᶠ[𝓝 (e.symm y)]
      (fun z => laplace (pullbackMetric g e.symm) u (e z)) := by
    filter_upwards [e.open_source.mem_nhds (e.map_target hy)] with z hz
    have hh := laplace_chartTest_in_smooth_chart e he hes hg hu huc hus (e.map_source hz)
    simpa only [e.left_inv hz] using hh
  have ht : Tendsto (e : Y → Y) (𝓝 (e.symm y)) (𝓝 y) := by
    have hh := (e.continuousOn.continuousAt
      (e.open_source.mem_nhds (e.map_target hy))).tendsto
    simpa only [e.right_inv hy] using hh
  have hz : laplace (pullbackMetric g e.symm) u =ᶠ[𝓝 y] (fun _ => 0) :=
    notMem_tsupport_iff_eventuallyEq.mp hsep
  exact notMem_tsupport_iff_eventuallyEq.mpr (hEq.trans (hz.comp_tendsto ht))

end WeightedCalderon.GreenSource
end
