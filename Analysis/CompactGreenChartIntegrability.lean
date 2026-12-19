module

public import CompactGreenChartMeasure
public import Proof.CalderonN.EllipticCalculus

/-! Local integrability survives a genuine smooth chart, including a Green pole.
Only local Lebesgue integrability on the original open regular set is required.
Compact cutoffs, exact metric-volume transport and removal of the positive
smooth density prove the target result. No global column-integrability,
uniform Jacobian bound or regularity witness is assumed.
Reuses pinned BSD-3-Clause OpenAICalderon plateau cutoffs and density removal,
and Mathlib compact local integrability and Bochner multipliers.
New proof assembly: Codex AI primary Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem integrable_compactProduct_metricVolume
    {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {f φ : Y → ℝ} (hf : LocallyIntegrableOn f U)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x => f x * φ x) (CalderonN.chartVolumeMeasure U g) := by
  let ρ : Y → ℝ := fun x => Real.sqrt (g x).det
  have hρ : ContinuousOn ρ U := CalderonN.continuousOn_metricVolumeDensity hg
  have hcont : ContinuousOn (fun x => φ x * ρ x) (tsupport φ) :=
    (hφ.continuousOn.mul hρ).mono hφU
  obtain ⟨M,hM⟩ := hφc.bddAbove_image hcont.norm
  have hInt : IntegrableOn f (tsupport φ) := hf.integrableOn_compact_subset hφU hφc
  have hbound : ∀ᵐ x ∂volume.restrict (tsupport φ), ‖φ x * ρ x‖ ≤ M :=
    (ae_restrict_iff' (isClosed_tsupport φ).measurableSet).mpr
      (.of_forall fun x hx => hM (mem_image_of_mem _ hx))
  have hMul : IntegrableOn (fun x => f x * (φ x * ρ x)) (tsupport φ) :=
    hInt.mul_bdd (hcont.aemeasurable (isClosed_tsupport φ).measurableSet).aestronglyMeasurable hbound
  have hFull : Integrable (fun x => f x * (φ x * ρ x)) := by
    exact hMul.integrable_of_forall_notMem_eq_zero
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,mul_zero])
  have hWeighted : Integrable (fun x => ρ x * (f x * φ x)) (volume.restrict U) :=
    hFull.integrableOn.congr (.of_forall fun x => by ring)
  have hden := hρ.aemeasurable hU.measurableSet (μ := (volume : Measure Y))
  unfold CalderonN.chartVolumeMeasure
  apply (integrable_withDensity_iff_integrable_smul₀' hden.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
  simpa only [ρ,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul] using hWeighted

theorem locallyIntegrableOn_comp_smooth_chart_inverse
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric e.source g)
    {f : Y → ℝ} (hf : LocallyIntegrableOn f e.source) :
    LocallyIntegrableOn (f ∘ e.symm) e.target := by
  have hJac : ∀ x ∈ e.target, (CalderonN.coordinateJacobian e.symm x).det ≠ 0 :=
    fun x hx => CalderonN.coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hes he hx)
  have hMetric := smoothMetric_pullbackMetric_of_contDiffOn
    e.open_target hg hes (fun x hx => e.map_target hx) hJac
  apply (locallyIntegrableOn_iff e.open_target.isLocallyClosed).mpr
  intro K hKt hK
  let L := e.symm '' K
  have hL : IsCompact L := hK.image_of_continuousOn (e.symm.continuousOn.mono hKt)
  have hLs : L ⊆ e.source := by
    rintro x ⟨y,hy,rfl⟩
    exact e.map_target (hKt hy)
  obtain ⟨χ,hχ,hχc,hχs,hχone⟩ :=
    CalderonN.Elliptic.exists_plateau_cutoff e.open_source hL hLs
  have hi := integrable_compactProduct_metricVolume e.open_source hg hf hχ.continuous hχc hχs
  have ht := integrable_comp_smooth_chart_inverse_metricVolume e hes g hi
  have hloc := CalderonN.locallyIntegrableOn_of_integrable_chartVolume
    e.open_target hMetric ht
  apply (hloc.integrableOn_compact_subset hKt hK).congr
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  have hone : χ (e.symm y) = 1 := (hχone _ ⟨y,hy,rfl⟩).eq_of_nhds
  simp only [Function.comp_apply,hone,mul_one]

end WeightedCalderon.GreenSource
end
