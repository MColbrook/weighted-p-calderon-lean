module
public import PhysicalCollarEnergyCovariance
import Mathlib.Tactic
/-! Literal metric divergence energy covariance for ARBITRARY actual
vector values. This is the algebra needed for weak Sobolev gradients;
no scalar differentiability or desired field identity is assumed.
Codex AI, reusing the actual inverse/density
calculus and Mathlib matrix bilinear identities with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n]

theorem physical_metric_vector_energy_pullback
    (g : MetricField n) (F : X n → X n) (x : X n)
    (hJ : (coordinateJacobian F x).det≠0)
    (a b : I n → ℝ) :
    (∑ i,∑ j,divergenceCoeff (pullbackMetric g F) x i j *
      ((coordinateJacobian F x)ᵀ *ᵥ a) j *
      ((coordinateJacobian F x)ᵀ *ᵥ b) i) =
      |(coordinateJacobian F x).det| *
        ∑ i,∑ j,divergenceCoeff g (F x) i j * a j * b i := by
  classical
  let J := coordinateJacobian F x
  let C : Mat n := fun i j => divergenceCoeff g (F x) i j
  have hInvT : (J⁻¹)ᵀ * Jᵀ = 1 := by
    rw [←Matrix.transpose_mul,Matrix.mul_nonsing_inv J
      (isUnit_iff_ne_zero.mpr hJ),Matrix.transpose_one]
  have hPull : (J⁻¹*C*(J⁻¹)ᵀ) *ᵥ (Jᵀ *ᵥ a) = J⁻¹ *ᵥ (C *ᵥ a) := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_assoc (J⁻¹*C) (J⁻¹)ᵀ Jᵀ,hInvT,mul_one,
      Matrix.mulVec_mulVec]
  have hDot : dotProduct (Jᵀ *ᵥ b) (J⁻¹ *ᵥ (C *ᵥ a)) =
      dotProduct b (C *ᵥ a) := by
    rw [Matrix.mulVec_transpose,Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv J
        (isUnit_iff_ne_zero.mpr hJ),Matrix.vecMul_one]
  have hEnergy :
      dotProduct (Jᵀ *ᵥ b)
        ((fun i j => divergenceCoeff (pullbackMetric g F) x i j) *ᵥ
          (Jᵀ *ᵥ a)) =
      |J.det| * dotProduct b (C *ᵥ a) := by
    rw [divergence_matrix_pullbackMetric]
    change dotProduct (Jᵀ *ᵥ b)
      ((|J.det| • (J⁻¹*C*(J⁻¹)ᵀ)) *ᵥ (Jᵀ *ᵥ a)) = _
    rw [Matrix.smul_mulVec,hPull,dotProduct_smul,hDot]
    rfl
  have hSum (M : Mat n) (s t : I n → ℝ) :
      (∑ i,∑ j,M i j*s j*t i)=dotProduct t (M *ᵥ s) := by
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hSum,hSum]
  exact hEnergy

end WeightedCalderon.GreenSource
