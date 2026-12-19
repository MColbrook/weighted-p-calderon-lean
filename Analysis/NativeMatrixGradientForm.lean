
module
public import UniformLocalSource

/-! The ACTUAL native essentially bounded matrix form equals its literal gradient-coordinate sum, with true integrability. No tensor representation or coefficient-smoothness certificate. Codex AI; adapts own LinearizedWeakForm coordinate/integral proof, with root/statement_review actual generic matrix inverse reused; PDEAtlas Apache-2.0 coefficient multiplication and Mathlib L2/finite integration are attributed. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : Set (Space n)}

theorem matrix_form_eq_gradient_sum
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (u : H¹(Ω)) (v : H¹₀(Ω)) :
    Integrable (fun x => ∑ i,∑ j,A i j x *
      (wkpGradientCLM u x) j * (wkpGradientCLM v.val x) i)
      (SobolevSpace.domainMeasure n Ω) ∧
    interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
      ∫ x, ∑ i,∑ j,A i j x *
        (wkpGradientCLM u x) j * (wkpGradientCLM v.val x) i
        ∂SobolevSpace.domainMeasure n Ω := by
  classical
  have heq : (fun x => ∑ i,∑ j,A i j x *
      wkpCoordinateCLM (singleDerivIndex n j) u x * derivCoordCLM i v x)
      =ᵐ[SobolevSpace.domainMeasure n Ω]
      fun x => ∑ i,∑ j,A i j x *
        (wkpGradientCLM u x) j * (wkpGradientCLM v.val x) i := by
    filter_upwards [wkpGradientCLM_apply_ae u,wkpGradientCLM_apply_ae v.val]
      with x hu hv
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hu j,hv i]
    rfl
  have hint (i j : Fin n) := (LinearizedLocal.interior_term_integral A u v i j).1
  have hsum := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hint i j
  refine ⟨hsum.congr heq,?_⟩
  rw [interiorVariableCoeffForm_apply,← integral_congr_ae heq,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => hint i j]
  exact Finset.sum_congr rfl fun j _ => (LinearizedLocal.interior_term_integral A u v i j).2

end WeightedCalderon.GreenSource
end
