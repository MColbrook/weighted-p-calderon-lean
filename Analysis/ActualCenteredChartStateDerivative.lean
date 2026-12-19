module
public import ActualSmoothCenteredChartFlux
/-! Exact state derivative of the genuine centered joint chart flux.
The fixed-position chain rule is computed first. Joint differentiation is
then restricted to the true state inclusion, keeping the original density
and both adjoint chart-gradient maps. No derivative formula is a premise.
PDEAtlas/Mathlib calculus reused with pinned attribution; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear PDE.Analysis.Operator
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem actual_centered_chart_flux_fixed_state_hasFDerivAt {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y z : EuclideanSpace ℝ (Fin n))
    (hJ : DifferentiableAt ℝ J (chartGradientMap E y z+g (E.symm y))) :
    HasFDerivAt (fun w => actualCenteredChartFlux E J g (y,w))
      (inverseChartJacobianWeight E y •
        (chartGradientMap E y).adjoint.comp
          ((fderiv ℝ J (chartGradientMap E y z+g (E.symm y))).comp (chartGradientMap E y))) z := by
  have hInner := ((chartGradientMap E y).hasFDerivAt (x := z)).add_const (g (E.symm y))
  have hCenter := (hJ.hasFDerivAt.comp z hInner).sub_const (J (g (E.symm y)))
  have hOuter := ((chartGradientMap E y).adjoint.hasFDerivAt.comp z hCenter).const_smul
    (inverseChartJacobianWeight E y)
  simpa only [actualCenteredChartFlux,chartFlux,pullbackFlux] using! hOuter

theorem actual_centered_chart_flux_joint_state_derivative {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) (hg : ContDiff ℝ ∞ g)
    (y z w : EuclideanSpace ℝ (Fin n)) (hy : y ∈ E.target) :
    fderiv ℝ (actualCenteredChartFlux E J g) (y,z) (0,w) =
      inverseChartJacobianWeight E y • (chartGradientMap E y).adjoint
        (fderiv ℝ J (chartGradientMap E y z+g (E.symm y)) (chartGradientMap E y w)) := by
  have hOpen : IsOpen (E.target ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    E.open_target.prod isOpen_univ
  have hB : DifferentiableAt ℝ (actualCenteredChartFlux E J g) (y,z) :=
    ((actual_centered_chart_flux_joint_smooth_on_target E hE hEi J g hJ hg).contDiffAt
      (hOpen.mem_nhds ⟨hy,mem_univ z⟩)).differentiableAt (by simp)
  have hInr : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin n) => (y,t))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) z := by
    simpa only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).hasFDerivAt.add_const (y,0)
  have hComp := hB.hasFDerivAt.comp z hInr
  have hFixed := actual_centered_chart_flux_fixed_state_hasFDerivAt E J g y z
    (hJ.differentiable (by simp) _)
  have hEq := hComp.unique hFixed
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.smul_apply] using
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L w) hEq

end WeightedCalderon.CriticalRegularity
