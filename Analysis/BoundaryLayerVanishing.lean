module

public import BoundaryLayerProbe
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual dominated convergence of the tangential boundary-layer remainder,
plus the exact restriction of the transition derivative to its true thin
slab. The integrable majorant and all positive-height/support conditions
are explicit and verified in the smooth-test specialization. No normal
trace, limit formula for a weak flux, or PDE conclusion is assumed here.
Author: Codex AI; reuses pinned Mathlib filter DCT,
the genuine constructed transition/probe, and compact-test integrability. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ContDiff Topology

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem tendsto_integral_boundaryLayerCutoff_zero
    {n : ℕ} (μ : Measure (Space n)) (b : Space n → ℝ) (hb : Continuous b)
    (f : Space n → ℝ) (hf : Integrable f μ)
    (hpos : ∀ᵐ x ∂μ, f x ≠ 0 → 0 < b x) :
    Tendsto (fun h : ℝ ↦ ∫ x, boundaryLayerCutoff h (b x) * f x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  suffices ht : Tendsto (fun h : ℝ ↦ ∫ x, boundaryLayerCutoff h (b x) * f x ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, (0 : ℝ) ∂μ)) by simpa only [integral_zero] using ht
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
  · exact Filter.Eventually.of_forall (fun h ↦
      (((boundaryLayerCutoff_contDiff h).continuous.comp hb).aestronglyMeasurable).mul hf.aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun h ↦ Filter.Eventually.of_forall (fun x ↦ by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (boundaryLayerCutoff_bounds h (b x)).1]
      exact (mul_le_mul_of_nonneg_right (boundaryLayerCutoff_bounds h (b x)).2 (norm_nonneg _)).trans_eq (one_mul _)))
  · exact hf.norm
  · filter_upwards [hpos] with x hx
    by_cases hfx : f x = 0
    · simp only [hfx,mul_zero]
      exact tendsto_const_nhds
    · have hbx : 0 < b x := hx hfx
      have heq : (fun h : ℝ ↦ boundaryLayerCutoff h (b x) * f x) =ᶠ[𝓝[>] 0] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hbx)] with h hh hhbx
        rw [boundaryLayerCutoff_zero_of_thickness_le hh hhbx.le,zero_mul]
      exact tendsto_const_nhds.congr' heq.symm

 theorem tendsto_integral_smoothTest_fderiv_boundaryLayer_zero
    {n : ℕ} (Ω R : TopologicalSpace.Opens (Space n)) (b : Space n → ℝ) (hb : Continuous b)
    (η : SmoothTest R) (F : Space n → Space n) (hF : Continuous F)
    (hpos : ∀ x ∈ (Ω : Set (Space n)) ∩ tsupport (η : Space n → ℝ), 0 < b x) :
    Tendsto (fun h : ℝ ↦ ∫ x, boundaryLayerCutoff h (b x) *
      fderiv ℝ (η : Space n → ℝ) x (F x) ∂domainMeasure Ω) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_integral_boundaryLayerCutoff_zero (domainMeasure Ω) b hb
    (fun x ↦ fderiv ℝ (η : Space n → ℝ) x (F x))
    ((integrable_smoothTest_fderiv_continuous R η F hF).integrableOn)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ hne
  have hxη : x ∈ tsupport (η : Space n → ℝ) := by
    by_contra hout
    apply hne
    rw [fderiv_of_notMem_tsupport ℝ hout]
    rfl
  exact hpos x ⟨hxΩ,hxη⟩

 theorem integral_transition_derivative_domain_eq_slab
    {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) (R : Set (Space n))
    (b : Space n → ℝ) (hb : Continuous b)
    (hside : ∀ x ∈ R, x ∈ Ω ↔ 0 < b x)
    (f : Space n → ℝ) (hf : ∀ x ∉ R, f x = 0) (h : ℝ) (hh : 0 < h) :
    (∫ x, deriv Real.smoothTransition (b x / h) * f x ∂domainMeasure Ω) =
      ∫ x in {x | b x ∈ Ioo 0 h}, deriv Real.smoothTransition (b x / h) * f x := by
  have hslab : MeasurableSet {x | b x ∈ Ioo 0 h} := hb.measurable measurableSet_Ioo
  change (∫ x in (Ω : Set (Space n)), deriv Real.smoothTransition (b x / h) * f x) = _
  rw [← integral_indicator Ω.isOpen.measurableSet,← integral_indicator hslab]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hxR : x ∈ R
  · by_cases hxΩ : x ∈ Ω
    · have hbx : 0 < b x := (hside x hxR).mp hxΩ
      by_cases hbh : b x < h
      · have hs : x ∈ {x | b x ∈ Ioo 0 h} := ⟨hbx,hbh⟩
        simp only [indicator_of_mem hxΩ,indicator_of_mem hs]
      · have hs : x ∉ {x | b x ∈ Ioo 0 h} := fun hx ↦ hbh hx.2
        have hw : deriv Real.smoothTransition (b x / h) = 0 :=
          transition_derivative_zero_of_one_le ((le_div_iff₀ hh).mpr (by simpa only [one_mul] using le_of_not_gt hbh))
        simp only [indicator_of_mem hxΩ,indicator_of_notMem hs,hw,zero_mul]
    · have hbx : b x ≤ 0 := le_of_not_gt (fun hbp ↦ hxΩ ((hside x hxR).mpr hbp))
      have hs : x ∉ {x | b x ∈ Ioo 0 h} := fun hx ↦ (not_lt_of_ge hbx) hx.1
      simp only [indicator_of_notMem hxΩ,indicator_of_notMem hs]
  · have hfx : f x = 0 := hf x hxR
    by_cases hxΩ : x ∈ Ω
    · rw [indicator_of_mem hxΩ,hfx,mul_zero]
      by_cases hs : x ∈ {x | b x ∈ Ioo 0 h}
      · rw [indicator_of_mem hs,hfx,mul_zero]
      · rw [indicator_of_notMem hs]
    · rw [indicator_of_notMem hxΩ]
      by_cases hs : x ∈ {x | b x ∈ Ioo 0 h}
      · rw [indicator_of_mem hs,hfx,mul_zero]
      · rw [indicator_of_notMem hs]

end WeightedCalderon.WeakProblem
