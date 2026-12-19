module
public import PhysicalCollarMetricPullback
public import Proof.CalderonN.MetricPullback
import Mathlib.Tactic

/-! Genuine local coordinate covariance of the LITERAL physical
Dirichlet density. The coefficient transformation has the actual
absolute Jacobian and both inverse derivative factors. The scalar
gradients are the true derivatives of the composed scalars.
This is an analytic step for the source normal-collar common paste;
no global extension of the collar map or whole-domain realization
is assumed or concluded. Codex AI, reusing
the pinned OpenAICalderon metric determinant/chain rules (BSD-3-Clause)
and Mathlib matrix inverse/bilinear calculus (Apache-2.0). -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN Matrix
open scoped ContDiff Matrix Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem divergence_matrix_pullbackMetric
    (g : MetricField n) (F : X n → X n) (x : X n) :
    let C : Mat n := fun i j => divergenceCoeff g (F x) i j
    (fun i j => divergenceCoeff (pullbackMetric g F) x i j) =
      |(coordinateJacobian F x).det| •
        ((coordinateJacobian F x)⁻¹ *
          C *
          ((coordinateJacobian F x)⁻¹)ᵀ) := by
  dsimp only
  have hC (h : MetricField n) (y : X n) :
      (fun i j => divergenceCoeff h y i j) =
        chartVolume h y • (h y)⁻¹ := rfl
  rw [hC,hC,chartVolume_pullbackMetric]
  simp only [pullbackMetric,Matrix.mul_inv_rev,
    Matrix.transpose_nonsing_inv,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,mul_assoc]

theorem coordinate_gradient_comp_of_differentiableAt
    (F : X n → X n) (u : X n → ℝ) (x : X n)
    (hF : DifferentiableAt ℝ F x) (hu : DifferentiableAt ℝ u (F x)) :
    (fun i => coordDeriv i (u ∘ F) x) =
      (coordinateJacobian F x)ᵀ *ᵥ (fun i => coordDeriv i u (F x)) := by
  funext i
  rw [coordDeriv,(hu.hasFDerivAt.comp x hF.hasFDerivAt).fderiv]
  change fderiv ℝ u (F x) (fderiv ℝ F x (axis i)) = _
  conv_lhs => rw [← vector_eq_sum_axis (fderiv ℝ F x (axis i))]
  simp only [map_sum,map_smul,smul_eq_mul,coordinateJacobian]
  rfl

theorem physical_dirichlet_density_pullbackMetric
    (g : MetricField n) (F : X n → X n) (u v : X n → ℝ) (x : X n)
    (hF : DifferentiableAt ℝ F x)
    (hu : DifferentiableAt ℝ u (F x)) (hv : DifferentiableAt ℝ v (F x))
    (hJ : (coordinateJacobian F x).det≠0) :
    (∑ i,∑ j,divergenceCoeff (pullbackMetric g F) x i j *
      coordDeriv j (u ∘ F) x * coordDeriv i (v ∘ F) x) =
      |(coordinateJacobian F x).det| *
        ∑ i,∑ j,divergenceCoeff g (F x) i j *
          coordDeriv j u (F x) * coordDeriv i v (F x) := by
  classical
  let J := coordinateJacobian F x
  let C : Mat n := fun i j => divergenceCoeff g (F x) i j
  let U : I n → ℝ := fun i => coordDeriv i u (F x)
  let V : I n → ℝ := fun i => coordDeriv i v (F x)
  have hInvT : (J⁻¹)ᵀ * Jᵀ = 1 := by
    rw [←Matrix.transpose_mul,Matrix.mul_nonsing_inv J
      (isUnit_iff_ne_zero.mpr hJ),Matrix.transpose_one]
  have hPull : (J⁻¹*C*(J⁻¹)ᵀ) *ᵥ (Jᵀ *ᵥ U) = J⁻¹ *ᵥ (C *ᵥ U) := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_assoc (J⁻¹*C) (J⁻¹)ᵀ Jᵀ,hInvT,mul_one,
      Matrix.mulVec_mulVec]
  have hDot : dotProduct (Jᵀ *ᵥ V) (J⁻¹ *ᵥ (C *ᵥ U)) =
      dotProduct V (C *ᵥ U) := by
    rw [Matrix.mulVec_transpose,Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv J
        (isUnit_iff_ne_zero.mpr hJ),Matrix.vecMul_one]
  have hEnergy :
      dotProduct (fun i => coordDeriv i (v ∘ F) x)
        ((fun i j => divergenceCoeff (pullbackMetric g F) x i j) *ᵥ
          (fun j => coordDeriv j (u ∘ F) x)) =
      |J.det| * dotProduct V (C *ᵥ U) := by
    rw [coordinate_gradient_comp_of_differentiableAt F v x hF hv,
      coordinate_gradient_comp_of_differentiableAt F u x hF hu,
      divergence_matrix_pullbackMetric]
    change dotProduct (Jᵀ *ᵥ V)
      ((|J.det| • (J⁻¹*C*(J⁻¹)ᵀ)) *ᵥ (Jᵀ *ᵥ U)) = _
    rw [Matrix.smul_mulVec,hPull,dotProduct_smul,hDot]
    rfl
  convert hEnergy using 1 <;>
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,C,U,V] <;>
    apply Finset.sum_congr rfl <;> intro i hi <;>
    apply Finset.sum_congr rfl <;> intro j hj <;> ring

end WeightedCalderon.GreenSource
