module
public import Mathlib.Analysis.InnerProductSpace.PiL2
/-! Actual finite Euclidean basis expansion of a continuous bilinear map.
This supplies the literal z_i*z_j coefficient sum in D136, without an
assumed quadratic factorization. Codex AI; Mathlib's genuine
orthonormal-basis reconstruction and linearity are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem actual_euclidean_coordinate_expansion
    {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    z=∑ i : Fin n,z i • EuclideanSpace.basisFun (Fin n) ℝ i := by
  simpa only [EuclideanSpace.basisFun_repr] using
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z).symm

theorem actual_bilinear_euclidean_coordinate_expansion
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n)→L[ℝ]F)
    (z : EuclideanSpace ℝ (Fin n)) :
    B z z=∑ i : Fin n,∑ j : Fin n,(z i*z j) •
      B (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  have h := actual_euclidean_coordinate_expansion z
  calc
    B z z=B (∑ i : Fin n,z i • EuclideanSpace.basisFun (Fin n) ℝ i)
        (∑ j : Fin n,z j • EuclideanSpace.basisFun (Fin n) ℝ j) :=
      congrArg₂ (fun v w => B v w) h h
    _=_ := by
      simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_comm]

end WeightedCalderon
end
