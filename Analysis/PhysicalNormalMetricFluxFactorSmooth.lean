module
public import PhysicalNormalMetricConormal
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The exact physical normal-metric conormal factor is smooth and strictly
positive on the genuine chart source. Neither its two normalization factors
nor the pulled-back volume is replaced by an assumed density. Codex AI
Codex AI; actual chart nondegeneracy and standard matrix/Riesz
smooth calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩

theorem normalMetricPhysicalFluxFactor_smooth_positive
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (g : MetricField (m+1)) (hg : SmoothMetric E.source (pullbackMetric g E)) :
    ContDiffOn ℝ ∞ (normalMetricPhysicalFluxFactor E g) E.source ∧
      ∀ z∈E.source,0<normalMetricPhysicalFluxFactor E g z := by
  let Riesz := (InnerProductSpace.toDual ℝ (Space (m+1))).symm
  have hD : ContDiff ℝ ∞ (fun z =>
      (EuclideanSpace.proj (0:Fin (m+1))).comp (fderiv ℝ E.symm (E z))) :=
    contDiff_const.clm_comp ((hEi.fderiv_right (m := ∞) (by simp)).comp hE)
  have hCon : ContDiff ℝ ∞ (fun z => actualChartConormal E.symm 0 (E z)) := by
    change ContDiff ℝ ∞ (fun z => Riesz
      ((EuclideanSpace.proj (0:Fin (m+1))).comp (fderiv ℝ E.symm (E z))))
    exact Riesz.contDiff.comp hD
  have hNc : ∀ z∈E.source,actualChartConormal E.symm 0 (E z)≠0 :=
    fun z hz => actualChartConormal_ne_zero E.symm hEi hE 0 (E z) (E.map_source hz)
  have hJ : ∀ z∈E.source,(coordinateJacobian E z).det≠0 := by
    intro z hz
    simpa only [OpenPartialHomeomorph.symm_symm] using
      openPartial_inverse_coordinateJacobian_det_ne_zero E.symm hEi hE z hz
  have hDet : ContDiffOn ℝ ∞ (fun z => (coordinateJacobian E z).det) E.source :=
    contDiffOn_det_of_entries (fun i j =>
      (contDiff_coordinateJacobian_entry E hE i j).contDiffOn)
  have hNorm : ContDiffOn ℝ ∞ (fun z => ‖actualChartConormal E.symm 0 (E z)‖⁻¹) E.source :=
    (hCon.contDiffOn.norm ℝ hNc).inv (fun z hz => norm_ne_zero_iff.mpr (hNc z hz))
  have hAbs : ContDiffOn ℝ ∞ (fun z => |(coordinateJacobian E z).det|⁻¹) E.source :=
    (hDet.abs hJ).inv (fun z hz => abs_ne_zero.mpr (hJ z hz))
  refine ⟨hNorm.mul hAbs |>.mul (contDiffOn_metric_volume hg),?_⟩
  intro z hz
  apply mul_pos
  · exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hNc z hz)))
      (inv_pos.mpr (abs_pos.mpr (hJ z hz)))
  · exact Real.sqrt_pos.mpr (hg.2 z hz).det_pos

end WeightedCalderon.GreenSource
