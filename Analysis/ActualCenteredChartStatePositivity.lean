module
public import ActualCenteredChartStateDerivative
public import ActualChartGradientGeometry
public import FluxDerivative
/-! Actual chart state coefficients are positive definite on the noncritical
attained range where the true modified flux derivative equals the p-flux
derivative. Symmetry follows from the genuine p-flux, positivity from the
actual inverse-chart derivative and positive volume density. No global
symmetry/positivity of a modified flux outside the attained range is asserted.
Attributed PDEAtlas/Mathlib and original tensor proofs reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear PDE.Analysis.Operator
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem actual_centered_chart_state_matrix_posDef_on_pflux_range {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) (hg : ContDiff ℝ ∞ g)
    (p : ℝ) (hp : 1<p) (y z : EuclideanSpace ℝ (Fin n)) (hy : y∈E.target)
    (hQ : chartGradientMap E y z+g (E.symm y)≠0)
    (hDJ : fderiv ℝ J (chartGradientMap E y z+g (E.symm y)) =
      fluxDerivative p 1 (chartGradientMap E y z+g (E.symm y))) :
    Matrix.PosDef (fun i j => fderiv ℝ (actualCenteredChartFlux E J g) (y,z)
      (0,EuclideanSpace.single j 1) i) := by
  let T := chartGradientMap E y
  let q := T z+g (E.symm y)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    inverseChartJacobianWeight E y • T.adjoint.comp ((fluxDerivative p 1 q).comp T)
  have hMat : (fun i j => fderiv ℝ (actualCenteredChartFlux E J g) (y,z)
      (0,EuclideanSpace.single j 1) i) =
      (fun i j => L (EuclideanSpace.single j 1) i) := by
    funext i j
    have h := actual_centered_chart_flux_joint_state_derivative E hE hEi J g hJ hg
      y z (EuclideanSpace.single j 1) hy
    rw [hDJ] at h
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
  rw [hMat]
  have hT : Function.Injective T := actual_chartGradientMap_injective_on_target
    E (hE.of_le (by simp)) (hEi.of_le (by simp)) y hy
  have hJac : 0 < inverseChartJacobianWeight E y :=
    inverseChartJacobianWeight_pos_on_target E (hE.of_le (by simp)) (hEi.of_le (by simp)) hy
  apply actual_coordinate_matrix_posDef_of_symmetric_positive_operator L
  · intro u v
    dsimp only [L]
    simp only [smul_apply,ContinuousLinearMap.comp_apply,inner_smul_right]
    rw [← T.adjoint.adjoint_inner_left,← T.adjoint.adjoint_inner_left,
      ContinuousLinearMap.adjoint_adjoint]
    exact congrArg (fun r : ℝ => inverseChartJacobianWeight E y*r)
      (fluxDerivative_symmetric p 1 q (T u) (T v))
  · intro v hv
    have hTv : T v≠0 := by
      intro hz
      exact hv (hT (by simpa only [map_zero] using hz))
    dsimp only [L]
    simp only [smul_apply,ContinuousLinearMap.comp_apply,inner_smul_right]
    rw [← T.adjoint.adjoint_inner_left,ContinuousLinearMap.adjoint_adjoint]
    exact mul_pos hJac (fluxDerivative_positive p 1 hp zero_lt_one q (T v) hQ hTv)

end WeightedCalderon.CriticalRegularity
