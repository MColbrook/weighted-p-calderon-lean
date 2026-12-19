module
public import NoncriticalEllipticity
public import PDE.Elliptic.Regularity.Quasilinear.Boundary.Chart.Coercivity
public import Mathlib.LinearAlgebra.Matrix.PosDef
/-! Genuine coordinate matrix positivity and injectivity of the actual chart
gradient map. Symmetry and strict quadratic positivity of a continuous-linear
operator imply Matrix.PosDef. The real inverse-chart derivative supplies an
actual positive lower singular bound, hence injectivity, at every target point.
Mathlib/PDEAtlas/project coordinate identities reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear PDE.Analysis.Operator
open WeightedCalderon.NonlinearRegularity
open scoped InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem actual_coordinate_matrix_posDef_of_symmetric_positive_operator {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hSym : ∀ u v,⟪u,L v⟫_ℝ=⟪v,L u⟫_ℝ)
    (hPos : ∀ v,v≠0 → 0<⟪v,L v⟫_ℝ) :
    Matrix.PosDef (fun i j => L (EuclideanSpace.single j 1) i) := by
  have hHerm : Matrix.IsHermitian (fun i j => L (EuclideanSpace.single j 1) i) := by
    apply Matrix.ext
    intro i j
    simpa only [Matrix.conjTranspose_apply,star_trivial,
      EuclideanSpace.inner_single_left,map_one,one_mul] using!
      hSym (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hHerm
  intro ξ hξ
  have hv : (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin n))≠0 := by
    intro hz
    apply hξ
    funext i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hz
  have hPositive := hPos (WithLp.toLp 2 ξ) hv
  rw [← matrix_quadratic_eq_inner L ξ] at hPositive
  simpa only [star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum,
    mul_comm,mul_left_comm,mul_assoc] using hPositive

theorem actual_chartGradientMap_injective_on_target {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (y : EuclideanSpace ℝ (Fin n)) (hy : y∈E.target) :
    Function.Injective (chartGradientMap E y) := by
  let C := max 1 ‖fderiv ℝ (fun z => E.symm z) y‖
  have hC : 0<C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : 0<C⁻¹ := inv_pos.mpr hC
  have hD := hasGradientLowerBound_of_inverseDerivative_norm_le E hE hEi hy hC
    (le_max_right 1 ‖fderiv ℝ (fun z => E.symm z) y‖)
  have hNorm (v : EuclideanSpace ℝ (Fin n)) :
      C⁻¹*‖v‖≤‖chartGradientMap E y v‖ :=
    norm_chartGradientMap_lower_bound E hE hc.le hD v
  intro z w hz
  have h := hNorm (z-w)
  rw [map_sub,hz,sub_self,norm_zero] at h
  have hn : ‖z-w‖=0 := by nlinarith only [h,hc,norm_nonneg (z-w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end WeightedCalderon.CriticalRegularity
