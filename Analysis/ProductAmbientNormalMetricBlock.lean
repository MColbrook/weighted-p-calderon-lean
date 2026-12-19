module
public import ProductAmbientNormalChart
public import Proof.CalderonPatch.ChartChange
import Mathlib.Tactic

/-! The real product Gauss block becomes the actual ambient normal-zero metric
block through the explicit signed continuous-linear equivalence. Every metric
entry is obtained from the actual derivative of the converted chart. No normal
block or change-of-coordinate certificate is assumed.
Reuse: pinned OpenAICalderon ChartChange and NativeBoundaryLayerCoefficients
(BSD-3-Clause), Mathlib Apache-2.0 Frechet chain rules.
Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem ambientNormalChart_hasNormalMetricBlock
    (g : MetricField (m+1))
    (e : OpenPartialHomeomorph (X m × ℝ) (X (m+1)))
    (he : ContDiff ℝ ∞ e)
    (hGauss : ∀ q ∈ e.source,
      metricPair g (e q) (fderiv ℝ e q (0,1)) (fderiv ℝ e q (0,1))=1 ∧
      ∀ v : X m,metricPair g (e q) (fderiv ℝ e q (0,1))
        (fderiv ℝ e q (v,0))=0) :
    HasNormalMetricBlock (0 : Fin (m+1))
      (pullbackMetric g (ambientNormalChart e)) (ambientNormalChart e).source := by
  have hD (z : X (m+1)) :
      fderiv ℝ (ambientNormalChart e) z =
        (fderiv ℝ e (signedLayerCoordinates.symm z)).comp
          signedLayerCoordinates.symm.toContinuousLinearMap := by
    exact ((he.differentiable (by simp) (signedLayerCoordinates.symm z)).hasFDerivAt.comp z
      signedLayerCoordinates.symm.hasFDerivAt).fderiv
  have hNormal : signedLayerCoordinates.symm (axis (0 : Fin (m+1))) =
      ((0 : X m),(1 : ℝ)) := by
    rw [← signedLayerCoordinates_axis_normal,ContinuousLinearEquiv.symm_apply_apply]
  have hTangent (k : Fin m) :
      signedLayerCoordinates.symm (axis k.succ) = ((axis k : X m),(0 : ℝ)) := by
    rw [← signedLayerCoordinates_axis_tangent,ContinuousLinearEquiv.symm_apply_apply]
  intro z hz j
  have hq : signedLayerCoordinates.symm z ∈ e.source :=
    (ambientNormalChart_mem_source e z).mp hz
  rw [CalderonPatch.pullbackMetric_apply,hD]
  change metricPair g (e (signedLayerCoordinates.symm z))
    (fderiv ℝ e (signedLayerCoordinates.symm z)
      (signedLayerCoordinates.symm (axis 0)))
    (fderiv ℝ e (signedLayerCoordinates.symm z)
      (signedLayerCoordinates.symm (axis j))) = if (0 : Fin (m+1))=j then 1 else 0
  rw [hNormal]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [hNormal]
    simpa using (hGauss _ hq).1
  · rw [hTangent]
    have hZero : (0 : Fin (m+1)) ≠ k.succ := by
      intro h
      have hv := congrArg Fin.val h
      change 0=k.val+1 at hv
      omega
    simpa only [if_neg hZero] using (hGauss _ hq).2 (axis k)

end WeightedCalderon.GreenSource
