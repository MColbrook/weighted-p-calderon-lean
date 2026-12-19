module

public import ReferenceLevelDifference

/-! Literal scalar components of actual oriented reference integrals.
The genuine Euclidean coordinate CLM commutes with the Bochner interval
integral. Both state and position primitive level differences therefore
have the exact scalar integral values needed for tangent-component bounds.
No coordinate/integral or numerical primitive certificate is supplied.
Reuse pinned ContinuousLinearMap.intervalIntegral_comp_comm, with attribution.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem normalReferencePrimitive_component_level_difference {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ 1 G) (y : EuclideanSpace ℝ (Fin n))
    (a b : ℝ) (i : Fin n) :
    normalReferencePrimitive G (y,b) i-normalReferencePrimitive G (y,a) i=
      ∫ t in a..b,G (y,t) i := by
  have hc : Continuous (fun t : ℝ => G (y,t)) :=
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hi := (EuclideanSpace.proj i).intervalIntegral_comp_comm
    (μ := volume) (hc.intervalIntegrable a b)
  have hv := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i)
    (normalReferencePrimitive_level_difference G hG y a b)
  simpa only [PiLp.sub_apply,EuclideanSpace.proj] using! hv.trans hi.symm

theorem normalReferencePositionPrimitive_component_level_difference {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n)×ℝ→EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ ∞ G) (y v : EuclideanSpace ℝ (Fin n))
    (a b : ℝ) (i : Fin n) :
    normalReferencePositionPrimitive G v (y,b) i-normalReferencePositionPrimitive G v (y,a) i=
      ∫ t in a..b,(fderiv ℝ G (y,t) (v,0)) i := by
  have hc : Continuous (fun t : ℝ => fderiv ℝ G (y,t) (v,0)) :=
    ((hG.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hi := (EuclideanSpace.proj i).intervalIntegral_comp_comm
    (μ := volume) (hc.intervalIntegrable a b)
  have hv := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i)
    (normalReferencePositionPrimitive_level_difference G hG y v a b)
  simpa only [PiLp.sub_apply,EuclideanSpace.proj] using! hv.trans hi.symm

end WeightedCalderon.CriticalRegularity
