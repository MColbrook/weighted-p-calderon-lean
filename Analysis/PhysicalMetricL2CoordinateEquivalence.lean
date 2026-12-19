module
public import PhysicalMetricMeasurePreserving
public import PhysicalInverseMetricPullback
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic
/-! ALL rough metric-L2 sources have a genuine linear isometric
coordinate equivalence. Both forward and inverse AE representatives
are the actual physical maps. The entire metric-measure law and
actual inverse germs construct surjectivity; no L2 source-conversion
or inverse certificate is supplied.
Codex AI; attributed metric Jacobian/inverse
proofs and Mathlib measure-preserving Lp composition reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem exists_actual_metric_volume_L2_coordinate_equiv
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (g₁ g₂ : MetricField n)
    (hg₁ : SmoothMetric E.source g₁) (hg₂ : SmoothMetric E.target g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source) :
    ∃ T : Lp ℝ 2 (metricVolumeMeasure E.target g₂) ≃ₗᵢ[ℝ]
        Lp ℝ 2 (metricVolumeMeasure E.source g₁),
      (∀ f,(T f : X n→ℝ)=ᵐ[metricVolumeMeasure E.source g₁]
        (fun x => f (E x))) ∧
      ∀ f,(T.symm f : X n→ℝ)=ᵐ[metricVolumeMeasure E.target g₂]
        (fun y => f (E.symm y)) := by
  let μ₁ := metricVolumeMeasure E.source g₁
  let μ₂ := metricVolumeMeasure E.target g₂
  have hPres : MeasurePreserving E μ₁ μ₂ :=
    actual_physical_map_preserves_metric_volume E hE g₁ g₂ hg₁ hg₂ hMetric
  have hInverse := actual_inverse_metric_pullback_of_source_agreement E
    hE.contDiffOn hEi.contDiffOn g₁ g₂ hMetric
  have hPresInv : MeasurePreserving E.symm μ₂ μ₁ :=
    actual_physical_map_preserves_metric_volume E.symm hEi g₂ g₁ hg₂ hg₁
      (fun y hy => (hInverse hy).symm)
  let P : Lp ℝ 2 μ₂ →ₗᵢ[ℝ] Lp ℝ 2 μ₁ :=
    Lp.compMeasurePreservingₗᵢ ℝ E hPres
  let Q : Lp ℝ 2 μ₁ →ₗᵢ[ℝ] Lp ℝ 2 μ₂ :=
    Lp.compMeasurePreservingₗᵢ ℝ E.symm hPresInv
  have hSource : ∀ᵐ x ∂μ₁,x∈E.source :=
    (withDensity_absolutelyContinuous (volume.restrict E.source)
      (fun x => ENNReal.ofReal (chartVolume g₁ x))).ae_le
        (ae_restrict_mem E.open_source.measurableSet)
  have hPQ (f : Lp ℝ 2 μ₁) : P (Q f)=f := by
    apply Lp.ext
    filter_upwards [
      Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving E.symm hPresInv f) hPres,
      hPres.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hPresInv),
      hSource] with x hP hQ hx
    exact hP.trans (hQ.trans (congrArg f (E.left_inv hx)))
  let T : Lp ℝ 2 μ₂ ≃ₗᵢ[ℝ] Lp ℝ 2 μ₁ :=
    LinearIsometryEquiv.ofSurjective P (fun f => ⟨Q f,hPQ f⟩)
  refine ⟨T,?_,?_⟩
  · intro f
    exact Lp.coeFn_compMeasurePreserving f hPres
  · intro f
    have hInv : T.symm f=Q f := by
      apply T.injective
      exact (T.apply_symm_apply f).trans (hPQ f).symm
    rw [hInv]
    exact Lp.coeFn_compMeasurePreserving f hPresInv

end WeightedCalderon.GreenSource
