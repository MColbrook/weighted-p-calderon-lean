module
public import ActualNativeH10Locality
public import PDE.Elliptic.Variational.DivergenceForm

/-! Locality of the literal native matrix form for EVERY H10 test.
The actual zero-level weak-gradient theorem makes the test gradient vanish
off its base support, so no regularity/negligibility of a room boundary is
assumed. Codex AI; attributed PDEAtlas native form/integral proofs and the
accepted genuine zero-extension Stampacchia locality theorem are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_local_native_matrix_form_congr
    {n : ℕ} {Ω : Set (ℝ^n)} (hΩ : MeasurableSet Ω)
    (A B : Fin n→Fin n→DerivLp n ∞ Ω)
    (S : Set (ℝ^n))
    (hAB : ∀ i j,∀ᵐ x ∂domainMeasure n Ω,x∈S → A i j x=B i j x)
    (U V : H¹₀(Ω))
    (hV : ∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) :
    variableCoeffForm (multiplicationCoefficientOperator A) U V=
      variableCoeffForm (multiplicationCoefficientOperator B) U V := by
  classical
  simp only [variableCoeffForm_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [inner_multiplicationCoefficient_eq_integral,
    inner_multiplicationCoefficient_eq_integral]
  apply integral_congr_ae
  filter_upwards [hAB i j,hV,
    actual_native_H10_derivative_zero_where_base_zero hΩ V i] with x hab hv hz
  by_cases hx : x∈S
  · rw [hab hx]
  · rw [hz (hv hx)]
    simp only [mul_zero]

end WeightedCalderon.CriticalRegularity
