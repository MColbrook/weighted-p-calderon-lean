module
public import PDE.Spaces.Sobolev.Calculus.Pullback.FirstOrder.GraphOperator
public import ExteriorPhysicalMatrixForm
public import PhysicalMatrixVectorEnergyCovariance
public import PhysicalLocalDiffeomorphismEnergy
import Mathlib.Tactic

/-! True full H1 graph pullback through a bounded chart: the actual
weak gradient, not a supplied representative, obeys the coordinate
chain rule. This exposes the pinned bounded Sobolev pullback for
literal physical matrix energy transport. Codex AI;
PDEAtlas genuine weak-chain/mollification/graph operator (Apache-2.0),
Mathlib finite AE products and actual metric algebra are attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables MeasureTheory Set Filter
open scoped Sobolev ENNReal ContDiff Matrix
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
variable {E : OpenPartialHomeomorph (X n) (X n)}

theorem actual_bounded_H1_pullback_gradient_ae
    (hE : ContDiff ℝ 1 E) (hEi : ContDiff ℝ 1 E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (u : WkpSpaceOn n 1 2 E.target) :
    (fun x => wkpGradientCLM (boundedW1pPullbackCLM hE hEi hTarget u) x) =ᵐ[domainMeasure n E.source]
    (fun x => WithLp.toLp 2
      ((coordinateJacobian E x)ᵀ *ᵥ (fun j => wkpGradientCLM u (E x) j))) := by
  have hRows := ae_all_iff.mpr
    (boundedW1pPullbackCLM_derivative_ae hE hEi hTarget u)
  have hOriginal := (quasiMeasurePreserving_partialHomeomorph hE hEi).ae
    (wkpGradientCLM_apply_ae u)
  filter_upwards [hRows,hOriginal,
    wkpGradientCLM_apply_ae (boundedW1pPullbackCLM hE hEi hTarget u)]
    with x hRow hOrig hGrad
  apply PiLp.ext
  intro i
  rw [hGrad i]
  change (boundedW1pPullbackCLM hE hEi hTarget u).val (singleDerivIndex n i) x = _
  rw [hRow i]
  change (∑ j,u.val (singleDerivIndex n j) (E x) *
      (PDE.partialDeriv i (fun z => E z) x) j) =
    ∑ j,coordinateJacobian E x j i * wkpGradientCLM u (E x) j
  apply Finset.sum_congr rfl
  intro j hj
  have huj := hOrig j
  change wkpGradientCLM u (E x) j=u.val (singleDerivIndex n j) (E x) at huj
  rw [huj]
  change u.val (singleDerivIndex n j) (E x) *
      (fderiv ℝ E x (EuclideanSpace.single i 1)) j =
    (fderiv ℝ E x (axis i)) j * u.val (singleDerivIndex n j) (E x)
  exact mul_comm _ _

end WeightedCalderon.GreenSource
