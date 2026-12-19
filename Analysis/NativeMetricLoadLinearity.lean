module
public import NativeMetricDivergenceTransport

/-! Real state scaling of the actual native matrix divergence law.
The drift vector acquires the same factor as the state; no new equation is
assumed. Reuse: actual native real CLMs and Mathlib finite inner products.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem actual_matrix_divergence_equation_state_smul
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (V : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω)
    (hEq : ∀ w : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
        -nativeMatrixBilinear A V (fun i => derivCoordCLM i w))
    (t : ℝ) :
    ∀ w : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) (t • u) w =
        -nativeMatrixBilinear A (fun i => t • V i) (fun i => derivCoordCLM i w) := by
  intro w
  rw [map_smul,smul_apply,hEq w]
  simp only [nativeMatrixBilinear,map_smul,real_inner_smul_left,smul_eq_mul,
    ←Finset.mul_sum]
  ring

end WeightedCalderon.CriticalRegularity
