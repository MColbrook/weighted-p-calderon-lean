module
public import ActualLocalMatrixFormCongruence
/-! Literal SAME-state local native form equality. Actual zero extension and
Stampacchia locality transfer equality of base readings to every weak
derivative on the equality set. No H2 or derivative agreement is input.
Codex AI; the attributed native level-set theorem and PDEAtlas actual
L2 representative/form identities are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_native_H10_derivative_agree_where_base_agree
    {n : ℕ} {Ω : Set (ℝ^n)} (hΩ : MeasurableSet Ω)
    (U W : H¹₀(Ω)) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,
      baseCoordCLM U x=baseCoordCLM W x →
        derivCoordCLM i U x=derivCoordCLM i W x := by
  have hB : (baseCoordCLM (U-W) : ℝ^n→ℝ)=ᵐ[domainMeasure n Ω]
      fun x => baseCoordCLM U x-baseCoordCLM W x := by
    simpa only [map_sub,Pi.sub_apply] using! Lp.coeFn_sub (baseCoordCLM U) (baseCoordCLM W)
  have hD : (derivCoordCLM i (U-W) : ℝ^n→ℝ)=ᵐ[domainMeasure n Ω]
      fun x => derivCoordCLM i U x-derivCoordCLM i W x := by
    simpa only [map_sub,Pi.sub_apply] using! Lp.coeFn_sub (derivCoordCLM i U) (derivCoordCLM i W)
  filter_upwards [hB,hD,
    actual_native_H10_derivative_zero_where_base_zero hΩ (U-W) i] with x hb hd hz
  intro h
  exact sub_eq_zero.mp (hd.symm.trans (hz (hb.trans (sub_eq_zero.mpr h))))

theorem actual_local_native_state_form_congr
    {n : ℕ} {Ω : Set (ℝ^n)} (hΩ : MeasurableSet Ω)
    (A : Fin n→Fin n→DerivLp n ∞ Ω) (S : Set (ℝ^n))
    (U W V : H¹₀(Ω))
    (hUW : ∀ᵐ x ∂domainMeasure n Ω,
      x∈S → baseCoordCLM U x=baseCoordCLM W x)
    (hV : ∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) :
    variableCoeffForm (multiplicationCoefficientOperator A) U V=
      variableCoeffForm (multiplicationCoefficientOperator A) W V := by
  classical
  simp only [variableCoeffForm_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [inner_multiplicationCoefficient_eq_integral,
    inner_multiplicationCoefficient_eq_integral]
  apply integral_congr_ae
  filter_upwards [hUW,hV,
    actual_native_H10_derivative_agree_where_base_agree hΩ U W j,
    actual_native_H10_derivative_zero_where_base_zero hΩ V i] with x huw hv heq hz
  by_cases hx : x∈S
  · rw [heq (huw hx)]
  · rw [hz (hv hx)]
    simp only [mul_zero]

end WeightedCalderon.CriticalRegularity
