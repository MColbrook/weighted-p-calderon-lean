module
public import ActualLocalMatrixFormCongruence

/-! Literal vector and scalar load locality for every native H10 test.
The true zero-level weak-gradient theorem makes all test derivatives zero
off a room whenever the test base vanishes there. No assumption on the
room boundary or on globally equal forcing is used. Reuses the accepted
native locality proof and PDEAtlas Team Apache-2.0 L2/form definitions.
Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_local_native_vector_load_congr
    {n : ℕ} {Ω : Set (ℝ^n)} (hΩ : MeasurableSet Ω)
    (F G : Fin n → DerivLp n 2 Ω) (S : Set (ℝ^n))
    (hFG : ∀ i,∀ᵐ x ∂domainMeasure n Ω,x∈S → F i x=G i x)
    (V : H¹₀(Ω))
    (hV : ∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) :
    (∑ i,⟪F i,derivCoordCLM i V⟫_ℝ)=
      ∑ i,⟪G i,derivCoordCLM i V⟫_ℝ := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hFG i,hV,
    actual_native_H10_derivative_zero_where_base_zero hΩ V i] with x hfg hv hz
  by_cases hx : x∈S
  · rw [hfg hx]
  · rw [hz (hv hx)]
    simp only [inner_zero_right]

theorem actual_local_native_scalar_load_congr
    {n : ℕ} {Ω : Set (ℝ^n)}
    (f g : DerivLp n 2 Ω) (S : Set (ℝ^n))
    (hfg : ∀ᵐ x ∂domainMeasure n Ω,x∈S → f x=g x)
    (V : H¹₀(Ω))
    (hV : ∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) :
    ⟪f,baseCoordCLM V⟫_ℝ=⟪g,baseCoordCLM V⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hfg,hV] with x hfg hv
  by_cases hx : x∈S
  · rw [hfg hx]
  · rw [hv hx]
    simp only [inner_zero_right]

theorem actual_local_native_linear_equation_transfer
    {n : ℕ} {Ω : Set (ℝ^n)} (hΩ : MeasurableSet Ω)
    (A B : Fin n → Fin n → DerivLp n ∞ Ω)
    (F G : Fin n → DerivLp n 2 Ω) (f g : DerivLp n 2 Ω)
    (S : Set (ℝ^n))
    (hAB : ∀ i j,∀ᵐ x ∂domainMeasure n Ω,x∈S → A i j x=B i j x)
    (hFG : ∀ i,∀ᵐ x ∂domainMeasure n Ω,x∈S → F i x=G i x)
    (hfg : ∀ᵐ x ∂domainMeasure n Ω,x∈S → f x=g x)
    (U : H¹₀(Ω))
    (hEq : ∀ V : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) →
      variableCoeffForm (multiplicationCoefficientOperator A) U V=
        (∑ i,⟪F i,derivCoordCLM i V⟫_ℝ)+⟪f,baseCoordCLM V⟫_ℝ) :
    ∀ V : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure n Ω,x∉S → baseCoordCLM V x=0) →
      variableCoeffForm (multiplicationCoefficientOperator B) U V=
        (∑ i,⟪G i,derivCoordCLM i V⟫_ℝ)+⟪g,baseCoordCLM V⟫_ℝ := by
  intro V hV
  calc
    _=variableCoeffForm (multiplicationCoefficientOperator A) U V :=
      (actual_local_native_matrix_form_congr hΩ A B S hAB U V hV).symm
    _=(∑ i,⟪F i,derivCoordCLM i V⟫_ℝ)+⟪f,baseCoordCLM V⟫_ℝ := hEq V hV
    _=_ := by
      rw [actual_local_native_vector_load_congr hΩ F G S hFG V hV,
        actual_local_native_scalar_load_congr f g S hfg V hV]

end WeightedCalderon.CriticalRegularity
