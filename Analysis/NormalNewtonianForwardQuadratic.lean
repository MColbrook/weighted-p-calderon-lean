module
public import CompactSmoothQuadraticRemainder
public import NormalLogWitnesses
/-! Uniform actual framed-normal forward Taylor error, with its genuine first
derivative derived from the SAME normal-coordinate witness. The compact Taylor
budget is constructed, not assumed. Codex AI; attributed normal geometry,
canonical frame and Mathlib compact mean-value calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n] [Nontrivial (Fin n)]
local notation "E" => X n

theorem exists_normalNewtonian_forward_quadratic_remainder
    (g : MetricField n) (hg : SmoothMetric univ g)
    (K Ω : Set E) (expMap : E×E → E) (hExp : ContDiff ℝ ∞ expMap)
    (R : ℝ) (hN : NormalCoordinates K Ω g expMap (fun _ => R))
    (q0 : E) (s t : ℝ) (ht : 0≤t) (hCenters : closedBall q0 s ⊆ K) :
    ∃ C>0,∀ q∈closedBall q0 s,∀ z∈closedBall (0 : E) t,
      ‖normalLogChartMap (fun q => smoothMetricFrame (g q)) expMap q z-q-
        frameVector (fun q => smoothMetricFrame (g q)) q z‖≤C*‖z‖^2 := by
  let e : Frame n := fun q => smoothMetricFrame (g q)
  let F : E×E → E := fun p => normalLogChartMap e expMap p.1 p.2
  have hF : ContDiff ℝ ∞ F := contDiff_normalLogChartFamily e
    (normalLogCanonicalFrame_smooth g hg) expMap hExp
  let A := closedBall q0 s ×ˢ closedBall (0 : E) t
  obtain ⟨C,hC,hTaylor⟩ := exists_compact_convex_smooth_quadratic_remainder
    univ A isOpen_univ ((isCompact_closedBall q0 s).prod (isCompact_closedBall 0 t))
    ((convex_closedBall q0 s).prod (convex_closedBall 0 t)) (subset_univ _)
    F hF.contDiffOn
  refine ⟨C,hC,fun q hq z hz => ?_⟩
  have h0 : (0 : E)∈closedBall (0 : E) t := mem_closedBall_self ht
  have hF0 : F (q,0)=q := normalLogChartMap_zero_of_normalCoordinates hN e (hCenters hq)
  have hSlice := (hF.differentiable (by simp) (q,0)).hasFDerivAt.comp (0 : E)
    (hasFDerivAt_prodMk_right q (0 : E))
  have hD : (fderiv ℝ F (q,0)) (0,z)=frameVector e q z := by
    have hh := congrArg (fun L : E →L[ℝ] E => L z) hSlice.fderiv
    change (fderiv ℝ (normalLogChartMap e expMap q) 0) z =
      (fderiv ℝ F (q,0)) (0,z) at hh
    rw [(hasFDerivAt_normalLogChartMap e expMap hExp q 0).fderiv] at hh
    have hfz : frameVector e q (0 : E)=0 := by
      simp only [frameVector,PiLp.zero_apply,zero_smul,Finset.sum_const_zero]
    have hFirst :
        ((normalVerticalJacobian expMap q (frameVector e q 0)).comp
          (frameVectorLinear e q)) z=frameVector e q z := by
      rw [hfz,ContinuousLinearMap.comp_apply,frameVectorLinear_apply]
      exact hN.vertical_zero (hCenters hq) e
        (normalLogCanonicalFrame_orthonormal g hg q) (frameVector e q z)
    exact hh.symm.trans hFirst
  have hp : ((q,z) : E×E)-(q,0)=(0,z) := by simp
  have hnrm : ‖((0,z) : E×E)‖=‖z‖ := by
    change max ‖(0 : E)‖ ‖z‖=‖z‖
    simp only [norm_zero,max_eq_right (norm_nonneg _)]
  have hh := hTaylor (q,0) ⟨hq,h0⟩ (q,z) ⟨hq,hz⟩
  rw [hF0,hp,hD,hnrm] at hh
  exact hh

end WeightedCalderon.DistributionRegularity
end
