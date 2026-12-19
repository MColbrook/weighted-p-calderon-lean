module
public import ActualTangentialH10LinearizedEquation
/-! Finite coordinate expansion for the genuine position/state derivative.
This is elementary continuous-linear algebra, with the pinned PDEAtlas
Jacobian coordinate identity reused under Apache-2.0. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem actual_product_linear_derivative_coordinate_expansion {n : ℕ}
    (L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (v w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    L (v,w) i = L (v,0) i +
      ∑ j,L (0,EuclideanSpace.single j 1) i * w j := by
  let M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.comp (ContinuousLinearMap.inr ℝ _ _)
  have hJac (j : Fin n) : jacobianMatrix M 0 i j =
      L (0,EuclideanSpace.single j 1) i := by
    rw [jacobianMatrix_apply_eq_fderiv M.differentiableAt]
    simp only [ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply,M]
  have hsum : (∑ j,L (0,EuclideanSpace.single j 1) i * w j) = L (0,w) i := by
    simpa only [hJac,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply,M] using
      sum_jacobianMatrix_mul (M.differentiableAt (x := 0)) w i
  rw [hsum]
  have hPair : (v,w) = (v,0)+(0,w) := by simp
  rw [hPair,map_add]
  rfl

end WeightedCalderon.CriticalRegularity
