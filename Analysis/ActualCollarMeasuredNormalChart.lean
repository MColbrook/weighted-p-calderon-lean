module
public import ActualCollarMeasuredChartRestriction
public import PhysicalCollarMetricPullback
import Mathlib.Tactic

/-! A genuine product normal chart supplies exactly the physical geometry
needed by the measured coefficient proof. A real open target restriction
keeps BOTH coordinate functions unchanged, derives a real smooth SPD
pullback and normal block, and retains the true side and boundary face.
No measured-jet or compatibility certificate is supplied.
Assembly: Codex AI; attributed source normal charts,
Mathlib target restriction and actual inverse-derivative metric calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem exists_measured_chart_of_actual_product_normal
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set Y))
    (i : Fin B.N) (x : Y) (hx : x ∈ (B.chart i).source)
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (e : OpenPartialHomeomorph (X m × ℝ) Y)
    (he : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hp : (flatProjection ((B.chart i) x),(0 : ℝ)) ∈ e.source)
    (hCenter : e (flatProjection ((B.chart i) x),0)=x)
    (hGauss : ∀ q ∈ e.source,
      metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (0,1))=1 ∧
      ∀ v : X m,metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (v,0))=0)
    (hSide : ∀ q ∈ e.source,e q ∈ (D.carrier : Set Y) ↔ 0 < q.2)
    (hFace : ∀ y : X m,(y,(0 : ℝ)) ∈ e.source →
      e (y,0)=(B.chart i).symm (flatEmbedding y)) :
    ∃ Ψ : OpenPartialHomeomorph Y Y,
      (Ψ : Y → Y)=ambientNormalChart e ∧
      signedLayerCoordinates (flatProjection ((B.chart i) x),(0 : ℝ)) ∈ Ψ.source ∧
      Ψ.target ⊆ (B.chart i).source ∧
      ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
      SmoothMetric Ψ.source (pullbackMetric g Ψ) ∧
      HasNormalMetricBlock 0 (pullbackMetric g Ψ) Ψ.source ∧
      (∀ z ∈ Ψ.source,Ψ z ∈ (D.carrier : Set Y) ↔ 0 < z 0) ∧
      ∀ y : X m,signedLayerCoordinates (y,0) ∈ Ψ.source →
        Ψ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y) := by
  let E := ambientNormalChart e
  let W : Set Y := (B.chart i).source
  let Ψ := restrictPhysicalNormalChartTarget E W (B.chart i).open_source
  have hSub : Ψ.source ⊆ E.source := by
    change E.source ∩ E ⁻¹' W ⊆ E.source
    exact inter_subset_left
  have hTarget : Ψ.target ⊆ W := by
    change E.target ∩ W ⊆ W
    exact inter_subset_right
  have hE : ContDiff ℝ ∞ E := ambientNormalChart_smooth e he
  have hEi : ContDiffOn ℝ ∞ E.symm E.target := ambientNormalChart_inverse_smooth e hi
  have hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source := hE.contDiffOn
  have hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target := by
    change ContDiffOn ℝ ∞ E.symm (E.target ∩ W)
    exact hEi.mono inter_subset_left
  have hG : SmoothMetric Ψ.source (pullbackMetric g Ψ) := by
    apply smoothMetric_pullbackMetric_of_contDiffOn Ψ.open_source hg hΨ
      (fun _ _ => mem_univ _)
    intro z hz
    exact coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hΨ hΨi hz)
  have hq : signedLayerCoordinates (flatProjection ((B.chart i) x),(0 : ℝ)) ∈ Ψ.source := by
    change _ ∈ E.source ∩ E ⁻¹' W
    refine ⟨?_,?_⟩
    · apply (ambientNormalChart_mem_source e _).mpr
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hp
    · change E (signedLayerCoordinates (flatProjection ((B.chart i) x),0)) ∈ W
      rw [ambientNormalChart_apply,hCenter]
      exact hx
  have hN : HasNormalMetricBlock 0 (pullbackMetric g E) E.source :=
    ambientNormalChart_hasNormalMetricBlock g e he hGauss
  refine ⟨Ψ,rfl,hq,hTarget,hΨ,hΨi,hG,?_,?_,?_⟩
  · intro z hz j
    exact hN z (hSub hz) j
  · intro z hz
    exact ambientNormalChart_side (D.carrier : Set Y) e hSide (hSub hz)
  · intro y hy
    have hpE : (y,(0 : ℝ)) ∈ e.source := by
      have hh := (ambientNormalChart_mem_source e _).mp (hSub hy)
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
    change E (signedLayerCoordinates (y,0))=_
    rw [ambientNormalChart_apply]
    exact hFace y hpE

end WeightedCalderon.GreenSource
