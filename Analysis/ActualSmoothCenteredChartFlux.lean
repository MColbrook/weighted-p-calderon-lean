module
public import ShiftedChartWeakFlux
/-! Genuine smooth jointly position-dependent centered chart flux.
The inverse-Jacobian absolute determinant is smooth on the actual target
because the smooth partial inverse has nonzero derivative determinant there.
The true volume weight and both adjoint gradient maps are retained.
PDEAtlas Team Apache-2.0 chart parameters/Jacobian finite-order proofs and
Mathlib joint Frechet calculus reused; Codex AI assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear PDE.Analysis.Operator
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
variable {n : ℕ}

def actualCenteredChartFlux
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (yz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  chartFlux E (fun w => J (w+g (E.symm yz.1))-J (g (E.symm yz.1))) yz.1 yz.2

theorem actual_centered_chart_flux_zero
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    actualCenteredChartFlux E J g (y,0) = 0 := by
  simp only [actualCenteredChartFlux,chartFlux,pullbackFlux,map_zero,zero_add,sub_self,smul_zero]

theorem actual_centered_chart_flux_joint_smooth_on_target
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (actualCenteredChartFlux E J g)
      (E.target ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hJac : ContDiffOn ℝ ∞ (inverseChartJacobianWeight E) E.target := by
    apply contDiffOn_infty.mpr
    intro d
    exact contDiffOn_inverseChartJacobianWeight_of_succ_of_contDiff_one E
      (hE.of_le (by simp)) (hEi.of_le (by simp)) (hEi.of_le (by simp))
  have hT : ContDiff ℝ ∞ (chartGradientMap E) := by
    change ContDiff ℝ ∞ (fun y => (fderiv ℝ (fun x => E x) (E.symm y)).adjoint)
    exact ContinuousLinearMap.adjoint.toContinuousLinearEquiv.contDiff.comp
      ((hE.fderiv_right (m := ∞) (by simp)).comp hEi)
  have hTJ : ContDiff ℝ ∞ (fun yz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      chartGradientMap E yz.1) := hT.comp contDiff_fst
  have hG : ContDiff ℝ ∞ (fun yz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      g (E.symm yz.1)) := hg.comp (hEi.comp contDiff_fst)
  have hAdj : ContDiff ℝ ∞ (fun yz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (chartGradientMap E yz.1).adjoint) := by
    have hA : ContDiff ℝ ∞ (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L.adjoint) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
        (F := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.contDiff
    exact hA.comp hTJ
  have hCore : ContDiff ℝ ∞ (fun yz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (chartGradientMap E yz.1).adjoint
        (J (chartGradientMap E yz.1 yz.2+g (E.symm yz.1))-J (g (E.symm yz.1)))) :=
    hAdj.clm_apply ((hJ.comp ((hTJ.clm_apply contDiff_snd).add hG)).sub (hJ.comp hG))
  have hJacJoint : ContDiffOn ℝ ∞
      (fun yz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => inverseChartJacobianWeight E yz.1)
      (E.target ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    hJac.comp contDiff_fst.contDiffOn (fun _ hy => hy.1)
  simpa only [actualCenteredChartFlux,chartFlux,pullbackFlux] using! hJacJoint.smul hCore.contDiffOn

end WeightedCalderon.CriticalRegularity
