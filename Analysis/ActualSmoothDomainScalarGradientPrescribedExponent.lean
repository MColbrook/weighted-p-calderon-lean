module
public import ActualGlobalHolderScalarVectorForcing
public import ActualSmoothDomainPrescribedGradientGlobal
import Mathlib.Tactic
/-! Original scalar divergence-form Dirichlet data give a SAME prescribed-
exponent weak-gradient reading on the ENTIRE true closed smooth domain.
The global real Holder extension and vector forcing are actual constructions;
no derivative of f, chart equation, gradient bound, trace or regularity
certificate is supplied. This is qualitative first-gradient regularity,
not the second-derivative Schauder isomorphism or parameter IFT. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_domain_scalar_closed_gradient_prescribed_exponent
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hClosed : closure (D.carrier : Set (Space (m+1)))⊆O)
    (a : CalderonN.MetricField (m+1)) (ha : CalderonN.SmoothMetric O a)
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (hB : ∀ i j,(B i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => a x i j)
    (U : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
    (f0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (f : Space (m+1) → ℝ)
    (hf0 : (f0 : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ<1)
    (hf : HolderOnWith M γ f (closure (D.carrier : Set (Space (m+1)))))
    (hWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V=
        ⟪f0,baseCoordCLM V⟫_ℝ) :
    ∃ (C : ℝ≥0) (G : Fin (m+1) → Space (m+1) → ℝ),
      (∀ i,ContinuousOn (G i) (closure (D.carrier : Set (Space (m+1))))) ∧
      (∀ i,HolderOnWith C γ (G i) (closure (D.carrier : Set (Space (m+1))))) ∧
      ∀ i,G i =ᵐ[SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1)))] derivCoordCLM i U := by
  obtain ⟨F,Fr,C,hF,hCont,hHolder,hForcing⟩ :=
    exists_actual_global_holder_scalar_vector_forcing
      (D.carrier : Set (Space (m+1))) D.carrier.isOpen D.bounded
      f0 f hf0 hγ0 hγ1.le hf
  have hVectorWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V=
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ := fun V => (hWeak V).trans (hForcing V).symm
  exact exists_actual_smooth_domain_closed_gradient_prescribed_exponent
    D O hO hClosed a ha B hB U F Fr hF hγ0 hγ1 hHolder hVectorWeak

end WeightedCalderon.CriticalRegularity
